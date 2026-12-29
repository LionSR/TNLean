/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryExpansion
public import TNLean.PEPS.ParentHamiltonian.Gap.RegionOverlap
public import TNLean.PEPS.Graph.Region.RegionBonds
public import QICLean.ManyBody.Dynamics.OneDimensionalImaginaryTime
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Boundary locality without compatibility between regions

Assume the logarithm of the open Gram matrix is a sum of interactions on
the virtual boundary. Near each of the two interfaces choose levels starting
at zero on the terms crossing the interface. The variation of the level in
each term and the strength meeting a level are bounded. If the first `N`
layers around the two interfaces are disjoint and miss the opposite end,
the product error decays faster than every fixed exponential in `N`.

All interactions used here belong to the same boundary. In particular,
restricting the interaction to part of that boundary does not invoke an
open tensor of a different PEPS region. The locality estimate for imaginary
time comes from `ManyBody.Interaction.norm_exp_mul_exp_neg_add_levels_sub_le`.
-/

@[expose] public section

open NormedSpace ManyBody Finset
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Overlap.Boundary

variable {I ι : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [Fintype ι] {S : ι → Finset I}

local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- Neighborhood through level `k`. -/
def zone (δ : I → ℕ) (k : ℕ) : Finset I := univ.filter fun i ↦ δ i ≤ k

/-- Terms supported within a set of boundary sites. -/
def inside (S : ι → Finset I) (D : Finset I) : Finset ι := univ.filter fun i ↦ S i ⊆ D

/-- The restriction to a set of sites, acting on the entire boundary. -/
noncomputable def restriction (Φ : Interaction X S) (D : Finset I) : Op :=
  ∑ i ∈ inside S D, Φ.term i

/-- A choice of levels measuring distance from the interactions which
cross from `U` to its complement. `V` is the opposite interface. -/
structure Levels (Φ : Interaction X S) (U V : Finset I) (δ : I → ℕ)
    (r N : ℕ) (J : ℝ) : Prop where
  /-- A term can increase the level by at most `r`. -/
  range : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, δ x ≤ δ y + r
  /-- Bound the total interaction strength touching a given level. -/
  strength : ∀ j, ∑ i with ∃ x ∈ S i, δ x = j, ‖Φ.term i‖ ≤ J
  /-- The interactions crossing the cut are supported at level zero. -/
  crossing : ∀ i, ¬ S i ⊆ Uᶜ → ¬ S i ⊆ U → ∀ x ∈ S i, δ x = 0
  /-- The truncated neighborhood does not reach the opposite interface. -/
  away : Disjoint (zone δ (N * r)) V

/-- Norm bound for each relative exponential. -/
noncomputable def cutNorm (r : ℕ) (J : ℝ) : ℝ :=
  Real.exp (J * Real.exp (Real.exp (2 * ((r + 1) * J)) - 1))

/-- Prefactor in the localization error for a cut at scale `θ`. -/
noncomputable def cutError (r : ℕ) (J θ : ℝ) : ℝ :=
  2 * J * Real.exp (Real.exp (2 * ((r + 1) * J) / θ) - 1) *
    Real.exp (2 * (J * Real.exp (Real.exp (2 * ((r + 1) * J)) - 1)))

/-- Prefactor for the relative Gram product and the physical projection defect. -/
noncomputable def localityConstant (r : ℕ) (J θ : ℝ) : ℝ :=
  4 * cutNorm r J ^ 3 * cutError r J θ

variable (Φ : Interaction X S)

private def kept (S : ι → Finset I) (U : Finset I) (t : Finset ι) : Finset ι :=
  t.filter fun i ↦ S i ⊆ Uᶜ ∨ S i ⊆ U

/-- The terms meeting both sides of the cut of `U`. -/
def crossingTerms (S : ι → Finset I) (U : Finset I) : Finset ι :=
  univ.filter fun i ↦ ¬ (S i ⊆ Uᶜ ∨ S i ⊆ U)

/-- Empty supports, if present, are already counted in every restriction. -/
private noncomputable def endSum (U : Finset I) : Op :=
  ∑ i with S i ⊆ U ∧ ¬ S i ⊆ Uᶜ, Φ.term i

omit [Fintype ι] in
private lemma sum_support (t : Finset ι) (D : Finset I)
    (h : ∀ i ∈ t, S i ⊆ D) :
    (∑ i ∈ t, Φ.term i) ∈ supportedOperators X D :=
  sum_mem fun i hi ↦ supportedOperators_mono (h i hi) (Φ.mem i)

private lemma restriction_support (D : Finset I) :
    restriction Φ D ∈ supportedOperators X D :=
  sum_support Φ _ _ fun _ hi ↦ (mem_filter.mp hi).2

private lemma endSum_support (U : Finset I) :
    endSum Φ U ∈ supportedOperators X U :=
  sum_support Φ _ _ fun _ hi ↦ (mem_filter.mp hi).2.1

private lemma kept_sum (U D : Finset I) (hu : U ⊆ D) :
    ∑ i ∈ kept S U (inside S D), Φ.term i = restriction Φ (Uᶜ ∩ D) + endSum Φ U := by
  classical
  unfold restriction endSum
  rw [← sum_union]
  · congr 1
    ext i
    simp only [kept, inside, mem_filter, mem_univ, true_and, mem_union, subset_inter_iff]
    have h : S i ⊆ U → S i ⊆ D := fun hi ↦ hi.trans hu
    tauto
  · rw [disjoint_left]
    intro i hi hi'
    exact (mem_filter.mp hi').2.2 ((subset_inter_iff.mp (mem_filter.mp hi).2).1)

private lemma kept_sum_all (U : Finset I) :
    ∑ i ∈ kept S U univ, Φ.term i = restriction Φ Uᶜ + endSum Φ U := by
  simpa [show inside S univ = univ by simp [inside]] using
    kept_sum Φ U univ (subset_univ U)

/-- Two relative exponentials are approximated by the same local operator. -/
private def Common (U V Z : Finset I) (M η : ℝ) (z : ℂ) : Prop :=
  ∃ W ∈ supportedOperators X Z,
    CutEstimate (z • Φ.hamiltonian) (z • (restriction Φ Uᶜ + endSum Φ U)) W M η ∧
      CutEstimate (z • restriction Φ Vᶜ) (z • (restriction Φ (Uᶜ ∩ Vᶜ) + endSum Φ U)) W M η

private lemma common_of_cut_on {U V Z : Finset I} {M η : ℝ} {z : ℂ} {W : Op}
    (hUV : Disjoint U V) (hZ : Disjoint Z V) (hs : W ∈ supportedOperators X Z)
    (hc : ∀ t : Finset ι, (∀ i, S i ⊆ Z → i ∈ t) →
      CutEstimate (z • ∑ i ∈ t, Φ.term i) (z • ∑ i ∈ kept S U t, Φ.term i) W M η) :
    Common Φ U V Z M η z := by
  have h₁ := hc univ (fun i _ ↦ mem_univ i)
  have h₂ := hc (inside S Vᶜ) (fun i hi ↦
    mem_filter.mpr ⟨mem_univ _, fun _ hx ↦ mem_compl.mpr (disjoint_left.mp hZ (hi hx))⟩)
  rw [kept_sum_all] at h₁
  rw [kept_sum Φ U Vᶜ (fun _ hu ↦ mem_compl.mpr (disjoint_left.mp hUV hu))] at h₂
  exact ⟨_, hs, h₁, h₂⟩

namespace Levels

variable {Φ : Interaction X S} {U V : Finset I} {δ : I → ℕ} {r N : ℕ} {J : ℝ}
    (h : Levels Φ U V δ r N J)

include h in
private lemma zero_level (i : ι) (hi : i ∈ crossingTerms S U) : S i ⊆ zone δ 0 := by
  intro x hx
  have ht := not_or.mp (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _, (h.crossing i ht.1 ht.2 x hx).le⟩

include h in
private lemma norm_removed : ‖∑ i ∈ crossingTerms S U, Φ.term i‖ ≤ J := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (h.strength 0))
  refine sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun _ _ _ ↦ norm_nonneg _
  have ht := not_or.mp (mem_filter.mp hi).2
  obtain ⟨x, hx, _⟩ := not_subset.mp ht.1
  exact mem_filter.mpr ⟨mem_univ _, x, hx, h.crossing i ht.1 ht.2 x hx⟩

include h in
private lemma level_strength (t : Finset ι) (j : ℕ) :
    ∑ i ∈ t with ∃ x ∈ S i, δ x = j, ‖Φ.term i‖ ≤ J :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
    fun _ _ _ ↦ norm_nonneg _).trans (h.strength j)

private def truncated (S : ι → Finset I) (U : Finset I) (δ : I → ℕ) (k : ℕ) : Finset ι :=
  (kept S U univ).filter (fun i ↦ ∀ x ∈ S i, δ x ≤ k)

private noncomputable def localCut (Φ : Interaction X S) (U : Finset I) (δ : I → ℕ)
    (k : ℕ) (z : ℂ) : Op :=
  let K := z • ∑ i ∈ truncated S U δ k, Φ.term i
  exp K * exp (-(K + z • ∑ i ∈ crossingTerms S U, Φ.term i))

include h in
private lemma cut_support (z : ℂ) :
    localCut Φ U δ (N * r) z ∈ supportedOperators X (zone δ (N * r)) := by
  let A := supportedOperators X (zone δ (N * r))
  have h₁ : z • ∑ i ∈ truncated S U δ (N * r), Φ.term i ∈ A :=
    A.smul_mem (sum_support Φ (truncated S U δ (N * r)) (zone δ (N * r))
      fun _ hi x hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2 x hx⟩) _
  have h₂ : z • ∑ i ∈ crossingTerms S U, Φ.term i ∈ A :=
    A.smul_mem (sum_support Φ (crossingTerms S U) (zone δ (N * r)) fun i hi x hx ↦ mem_filter.mpr
      ⟨mem_univ _, ((mem_filter.mp (h.zero_level i hi hx)).2.trans (Nat.zero_le _))⟩) _
  exact mul_mem (exp_mem_supportedOperators h₁)
    (exp_mem_supportedOperators (neg_mem (add_mem h₁ h₂)))

variable [Nonempty (Config X)]

include h in
private lemma both_norms (hr : 0 < r) (z : ℂ) (hz : ‖z‖ = 1) (t : Finset ι) :
    let K := z • ∑ i ∈ t, Φ.term i
    let P := z • ∑ i ∈ crossingTerms S U, Φ.term i
    ‖exp K * exp (-(K + P))‖ ≤ cutNorm r J ∧ ‖exp (K + P) * exp (-K)‖ ≤ cutNorm r J := by
  have hD : ∀ x ∈ zone δ 0, δ x = 0 := fun x hx ↦ Nat.eq_zero_of_le_zero (mem_filter.mp hx).2
  have hP := sum_support Φ (crossingTerms S U) (zone δ 0) h.zero_level
  have h₁ := Interaction.norm_exp_mul_exp_neg_add_levels_le hr
    (fun i _ ↦ h.range i) (h.level_strength t) hD hP z
  have h₂ := Interaction.norm_exp_add_mul_exp_neg_levels_le hr
    (fun i _ ↦ h.range i) (h.level_strength t) hD hP z
  simp only [hz, one_mul, mul_one] at h₁ h₂
  have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h.norm_removed
    (Real.exp_pos (Real.exp (2 * ((r + 1) * J)) - 1)).le)
  exact ⟨h₁.trans hm, h₂.trans hm⟩

include h in
private lemma cut_on (hr : 0 < r) (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (z : ℂ) (hz : ‖z‖ = 1) (t : Finset ι) (ht : ∀ i, S i ⊆ zone δ (N * r) → i ∈ t) :
    CutEstimate (z • ∑ i ∈ t, Φ.term i) (z • ∑ i ∈ kept S U t, Φ.term i)
      (localCut Φ U δ (N * r) z) (cutNorm r J) (cutError r J θ * θ ^ N) := by
  classical
  have hsum : ∑ i ∈ t, Φ.term i =
      (∑ i ∈ kept S U t, Φ.term i) + ∑ i ∈ crossingTerms S U, Φ.term i := by
    rw [← sum_union]
    · congr 1
      ext i
      have hre : i ∈ crossingTerms S U → i ∈ t := fun hi ↦ ht i fun x hx ↦
        mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp (h.zero_level i hi hx)).2.trans
          (Nat.zero_le _))⟩
      simp only [kept, crossingTerms, mem_union, mem_filter, mem_univ, true_and] at hre ⊢
      tauto
    · rw [disjoint_left]
      exact fun _ hi hi' ↦ (mem_filter.mp hi').2 (mem_filter.mp hi).2
  have htr : (kept S U t).filter (fun i ↦ ∀ x ∈ S i, δ x ≤ N * r) =
      truncated S U δ (N * r) := by
    ext i
    have hi : (∀ x ∈ S i, δ x ≤ N * r) → i ∈ t :=
      fun h' ↦ ht i fun x hx ↦ mem_filter.mpr ⟨mem_univ _, h' x hx⟩
    simp only [truncated, kept, mem_filter, mem_univ, true_and]
    tauto
  have hn := h.both_norms hr z hz (kept S U t)
  rw [hsum, smul_add]
  refine ⟨hn.1, hn.2, (h.both_norms hr z hz (truncated S U δ (N * r))).1, ?_⟩
  have hD : ∀ x ∈ zone δ 0, δ x = 0 := fun x hx ↦ Nat.eq_zero_of_le_zero (mem_filter.mp hx).2
  have hP := sum_support Φ (crossingTerms S U) (zone δ 0) h.zero_level
  have he := Interaction.norm_exp_mul_exp_neg_add_levels_sub_le hr (fun i _ ↦ h.range i)
    (h.level_strength (kept S U t)) hD hP z hN hθ hθ1
  simp only [htr, hz, one_mul, mul_one] at he
  refine he.trans ?_
  unfold cutError
  rw [mul_right_comm (2 * J * _) _ (θ ^ N), mul_right_comm (2 * J) _ (θ ^ N)]
  have hJ : 0 ≤ J := (norm_nonneg _).trans h.norm_removed
  gcongr <;> exact h.norm_removed

include h in
private lemma pair (hUV : Disjoint U V) (hr : 0 < r) (hN : 0 < N)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (z : ℂ) (hz : ‖z‖ = 1) :
    Common Φ U V (zone δ (N * r)) (cutNorm r J) (cutError r J θ * θ ^ N) z :=
  common_of_cut_on Φ hUV h.away (h.cut_support z) (h.cut_on hr hN hθ hθ1 z hz)

end Levels

/-- Control a cut by weighted support growth from the individual terms
crossing it. All admissible sets smaller than `N` lie in the neighborhood
`Z`, which must miss the opposite attachment `V`. -/
structure CutExpansion (Φ : Interaction X S) (U V Z : Finset I)
    (N : ℕ) (K μ : ℝ) where
  /-- Site contribution to growth of the support. -/
  a : ℝ
  /-- Uniform contribution to growth of the support. -/
  b : ℝ
  /-- The estimate is for increasing imaginary time. -/
  nonneg : 0 ≤ a
  /-- Admissible supports are preserved under adjoining an incident term. -/
  expansion : Expansion Φ univ a b μ
  /-- Each individual crossing term starts on an admissible support. -/
  source : expansion.Perturbation (crossingTerms S U) K
  /-- Small admissible supports lie near the cut. -/
  small : ∀ D, expansion.valid D → expansion.size D < N → D ⊆ Z
  /-- The local approximation is unchanged on removing the far interface. -/
  away : Disjoint Z V

/-- The resulting relative product error before the decay factor. -/
noncomputable def decayConstant (K : ℝ) : ℝ := 4 * K * Real.exp (4 * K)

namespace CutExpansion

private def crossingIn (S : ι → Finset I) (U : Finset I) (t : Finset ι) :=
  t.filter fun i ↦ ¬ (S i ⊆ Uᶜ ∨ S i ⊆ U)

omit [Fintype ι] in
private lemma split (U : Finset I) (t : Finset ι) :
    ∑ i ∈ t, Φ.term i =
      (∑ i ∈ kept S U t, Φ.term i) + ∑ i ∈ crossingIn S U t, Φ.term i :=
  (sum_filter_add_sum_filter_not _ _ _).symm

private noncomputable def approx (U Z : Finset I) (z : ℂ) : Op :=
  let H := z • ∑ i ∈ kept S U (inside S Z), Φ.term i
  let P := z • ∑ i ∈ crossingIn S U (inside S Z), Φ.term i
  exp H * exp (-(H + P))

private lemma approx_supported (U Z : Finset I) (z : ℂ) :
    approx Φ U Z z ∈ supportedOperators X Z := by
  let A := supportedOperators X Z
  have hs (t : Finset ι) (ht : t ⊆ inside S Z) : z • ∑ i ∈ t, Φ.term i ∈ A :=
    A.smul_mem (sum_support Φ t Z (fun i hi ↦ (mem_filter.mp (ht hi)).2)) z
  have h := hs (kept S U (inside S Z)) (filter_subset _ _)
  have hp := hs (crossingIn S U (inside S Z)) (filter_subset _ _)
  exact mul_mem (exp_mem_supportedOperators h) (exp_mem_supportedOperators (neg_mem (add_mem h hp)))

variable [Nonempty (Config X)] {Φ : Interaction X S}
    {U V Z : Finset I} {N : ℕ} {K μ : ℝ}
    (h : CutExpansion Φ U V Z N K μ)

include h in
private lemma estimate (hμ : 0 ≤ μ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (t : Finset ι) (ht : ∀ i, S i ⊆ Z → i ∈ t) :
    CutEstimate (z • ∑ i ∈ t, Φ.term i) (z • ∑ i ∈ kept S U t, Φ.term i)
      (approx Φ U Z z) (Real.exp K) (K * Real.exp (-μ * N) * Real.exp K) := by
  have ht' : inside S Z ⊆ t := fun i hi ↦ ht i (mem_filter.mp hi).2
  let p := h.expansion.restrict (subset_univ (kept S U t))
  have hr : crossingIn S U t ⊆ crossingTerms S U :=
    filter_subset_filter _ (subset_univ t)
  let q : p.Perturbation (crossingIn S U t) K :=
    ⟨fun i hi ↦ h.source.valid i (hr hi),
      (sum_le_sum_of_subset_of_nonneg hr fun _ _ _ ↦
        mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans h.source.bound⟩
  have hd : p.Beyond (kept S U (inside S Z)) N := by
    intro D hD i hi hi' hni
    exact le_of_not_gt fun hn ↦ hni (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      hi'.trans (h.small D hD hn)⟩, (mem_filter.mp hi).2⟩)
  have hl (i) (hi : i ∈ crossingIn S U t) (hni : i ∉ crossingIn S U (inside S Z)) :
      N ≤ p.size (S i) := by
    apply le_of_not_gt
    intro hn
    have hZ := h.small _ (q.valid i hi) hn
    exact hni (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hZ⟩, (mem_filter.mp hi).2⟩)
  rw [split Φ U t, smul_add]
  exact q.cut h.nonneg hμ hz (filter_subset_filter _ ht') hd
    (filter_subset_filter _ ht') hl

include h in
private lemma common (hUV : Disjoint U V) (hμ : 0 ≤ μ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Common Φ U V Z (Real.exp K) (K * Real.exp (-μ * N) * Real.exp K) z :=
  common_of_cut_on Φ hUV h.away (approx_supported Φ U Z z) (h.estimate hμ z hz)

end CutExpansion

variable {L E R H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype L] [Fintype E] [Fintype R] [Nonempty L] [Nonempty E] [Nonempty R]

private lemma factorization_of_common (b : Boundary X L E R)
    {Z : (L → E → R → ℂ) →ₗ[ℂ] H} {D F : Finset I} {M η : ℝ}
    (hg : b.HasGram Z (exp Φ.hamiltonian)) (hd : Φ.hamiltonian.IsHermitian)
    (h₁ : Common Φ b.left b.right D M η 1) (h₂ : Common Φ b.right b.left F M η (-1))
    (hsep : Disjoint D F) : HasFactorization Z (4 * M ^ 3 * η) := by
  let : Nonempty (Config X) := Nonempty.map b.pack inferInstance
  obtain ⟨U, hu, hl, hl'⟩ := h₁
  obtain ⟨W, hw, hk, hk'⟩ := h₂
  simp only [one_smul] at hl hl'
  simp only [neg_smul, one_smul, inter_comm b.rightᶜ b.leftᶜ] at hk hk'
  exact b.factorization_of_cuts hg hd (restriction_support Φ b.rightᶜ)
    (restriction_support Φ b.leftᶜ) (restriction_support Φ (b.leftᶜ ∩ b.rightᶜ))
    (endSum_support Φ b.left) (endSum_support Φ b.right) hl hl' hk hk'
    (commute_of_mem_supportedOperators_of_disjoint hu hw hsep)

/-- **Relative factorization with long-range terms.** Use a single growth
estimate per interface. The norm of a perturbation is charged by its own
support size, so the crossing terms need not all fit into a small region. -/
theorem factorization_of_expansions (b : Boundary X L E R)
    {Z : (L → E → R → ℂ) →ₗ[ℂ] H} {D F : Finset I} {N : ℕ} {K μ : ℝ}
    (hg : b.HasGram Z (exp Φ.hamiltonian)) (hd : Φ.hamiltonian.IsHermitian)
    (h₁ : CutExpansion Φ b.left b.right D N K μ)
    (h₂ : CutExpansion Φ b.right b.left F N K μ)
    (hsep : Disjoint D F) (hμ : 0 ≤ μ) :
    HasFactorization Z (decayConstant K * Real.exp (-μ * N)) := by
  let : Nonempty (Config X) := Nonempty.map b.pack inferInstance
  have h := factorization_of_common Φ b hg hd
    (h₁.common b.disjoint hμ 1 norm_one.le)
    (h₂.common b.disjoint.symm hμ (-1) (by simp)) hsep
  rw [decayConstant, show 4 * K = K + K + K + K by ring, Real.exp_add,
    Real.exp_add, Real.exp_add]
  convert h using 1
  ring

/-- **Finite-range boundary locality implies relative factorization.**
One interaction on the virtual boundary, with bounded variation and strength
per level measured from either interface, suffices. There is no assumption
on the boundary interactions of any other PEPS region. The scale `θ` is
arbitrary in `(0,1]`. -/
theorem factorization_of_levels (b : Boundary X L E R) {Z : (L → E → R → ℂ) →ₗ[ℂ] H}
    {r N : ℕ} {J θ : ℝ} {δ₁ δ₂ : I → ℕ}
    (hg : b.HasGram Z (exp Φ.hamiltonian)) (hd : Φ.hamiltonian.IsHermitian)
    (h₁ : Levels Φ b.left b.right δ₁ r N J) (h₂ : Levels Φ b.right b.left δ₂ r N J)
    (hsep : Disjoint (zone δ₁ (N * r)) (zone δ₂ (N * r)))
    (hr : 0 < r) (hN : 0 < N) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    HasFactorization Z (localityConstant r J θ * θ ^ N) := by
  let : Nonempty (Config X) := Nonempty.map b.pack inferInstance
  rw [localityConstant, mul_assoc]
  exact factorization_of_common Φ b hg hd
    (h₁.pair b.disjoint hr hN hθ hθ1 1 norm_one)
    (h₂.pair b.disjoint.symm hr hN hθ hθ1 (-1) (by simp)) hsep

end TNLean.PEPS.Overlap.Boundary

namespace TNLean.PEPS.Overlap.Triplet

open Matrix OpenRegion Boundary
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    {d : ℕ} (g : Triplet V) (A : Tensor Γ d)

/-- Each bond crossing the middle region supplies one boundary site. -/
abbrev site (e : RegionBoundaryEdge Γ g.Y) := Fin (A.bondDim e.val)

/-- Virtual coordinates of a PEPS on the boundary of the common region. -/
noncomputable def boundary : Boundary (g.site A) (g.L A) (g.E A) (g.R A) := by
  classical
  let L₀ := univ.filter fun b : RegionBoundaryEdge Γ g.Y ↦ bridge g.X g.Y b.val
  let R₀ := univ.filter fun b : RegionBoundaryEdge Γ g.Y ↦ bridge g.Y g.Z b.val
  let t := (g.middleBoundary A).symm
  have hl (x : g.L A × g.E A × g.R A) (b : RegionBoundaryEdge Γ g.Y)
      (hb : bridge g.X g.Y b.val) : t x b = x.1 ⟨b.val, hb⟩ :=
    (OpenRegion.second g.xy).first A x.1 ((g.rightLeg.equiv A).symm x.2) hb
  have hr (x : g.L A × g.E A × g.R A) (b : RegionBoundaryEdge Γ g.Y)
      (hb : bridge g.Y g.Z b.val) : t x b = x.2.2 ⟨b.val, hb⟩ := by
    change ((OpenRegion.second g.xy).equiv A).symm (x.1, (g.rightLeg.equiv A).symm x.2) b = _
    rw [(OpenRegion.second g.xy).second A _ _ ((g.rightLeg.cover _).mpr (.inr hb)),
      g.rightLeg.second A _ _ hb]
  refine ⟨L₀, R₀, ?_, t, ?_, ?_, ?_, ?_⟩
  · rw [disjoint_left]
    intro b h₁ h₂
    exact (OpenRegion.second g.xy).disjoint _ (mem_filter.mp h₁).2
      ((g.rightLeg.cover _).mpr (.inr (mem_filter.mp h₂).2))
  · intro x y
    constructor
    · intro h
      funext b
      let b' : RegionBoundaryEdge Γ g.Y :=
        ⟨b.val, ((OpenRegion.second g.xy).cover _).mpr (.inl b.property)⟩
      exact (hl x b' b.property).symm.trans
        ((h b' (mem_filter.mpr ⟨mem_univ _, b.property⟩)).trans (hl y b' b.property))
    · intro h b hb
      rw [hl x b (mem_filter.mp hb).2, hl y b (mem_filter.mp hb).2, h]
  · intro x y
    constructor
    · intro h
      funext b
      let b' : RegionBoundaryEdge Γ g.Y := ⟨b.val, ((OpenRegion.second g.xy).cover _).mpr
        (.inr ((g.rightLeg.cover _).mpr (.inr b.property)))⟩
      exact (hr x b' b.property).symm.trans
        ((h b' (mem_filter.mpr ⟨mem_univ _, b.property⟩)).trans (hr y b' b.property))
    · intro h b hb
      rw [hr x b (mem_filter.mp hb).2, hr y b (mem_filter.mp hb).2, h]
  · intro e r l l' b hb
    have ht := (((OpenRegion.second g.xy).cover _).mp b.property).resolve_left
      (fun h ↦ hb (mem_filter.mpr ⟨mem_univ _, h⟩))
    change ((OpenRegion.second g.xy).equiv A).symm (l, (g.rightLeg.equiv A).symm (e, r)) b =
      ((OpenRegion.second g.xy).equiv A).symm (l', (g.rightLeg.equiv A).symm (e, r)) b
    rw [(OpenRegion.second g.xy).second A _ _ ht, (OpenRegion.second g.xy).second A _ _ ht]
  · intro l e r r' b hb
    rcases ((OpenRegion.second g.xy).cover _).mp b.property with hx | ht
    · rw [hl _ _ hx, hl _ _ hx]
    have he := ((g.rightLeg.cover _).mp ht).resolve_right
      (fun h ↦ hb (mem_filter.mpr ⟨mem_univ _, h⟩))
    change ((OpenRegion.second g.xy).equiv A).symm (l, (g.rightLeg.equiv A).symm (e, r)) b =
      ((OpenRegion.second g.xy).equiv A).symm (l, (g.rightLeg.equiv A).symm (e, r')) b
    rw [(OpenRegion.second g.xy).second A _ _ ht, (OpenRegion.second g.xy).second A _ _ ht,
      g.rightLeg.first A _ _ he, g.rightLeg.first A _ _ he]

private lemma block_eq (x : g.L A → g.E A → g.R A → ℂ) :
    block (g.middleTensor A) x =
      toEuclideanLin (openRegionCoefficientMatrix A g.Y) ((g.boundary A).vector x) := by
  ext s
  change _ = (openRegionCoefficientMatrix A g.Y *ᵥ ((g.boundary A).vector x).ofLp) s
  rw [← openRegionMap_apply_eq_mulVec, openRegionMap_apply, ← Equiv.sum_comp (g.boundary A).pack,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Boundary.vector_apply]
  rfl

private lemma inner_gram {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℂ) (x y : EuclideanSpace ℂ κ) :
    ⟪toEuclideanLin M x, toEuclideanLin M y⟫_ℂ =
      ⟪x, toEuclideanLin (Mᴴ * M) y⟫_ℂ := by
  classical
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma hasGram {D : Matrix (Config (g.site A)) (Config (g.site A)) ℂ}
    (hd : D.IsHermitian)
    (hg : (openRegionCoefficientMatrix A g.Y)ᴴ * openRegionCoefficientMatrix A g.Y =
      exp D * exp D) :
    (g.boundary A).HasGram (block (g.middleTensor A)) (exp D) := by
  classical
  intro x y
  rw [g.block_eq A, g.block_eq A, inner_gram, inner_gram, hg, hd.exp.eq]

/-- A criterion on the actual PEPS boundary matrix, without grouping or
blocking hypotheses. The half-logarithm of the Gram matrix is the interaction
Hamiltonian. All constants refer to this one boundary. -/
theorem factorization_of_local_boundary {ι : Type*} [Fintype ι]
    {S : ι → Finset (RegionBoundaryEdge Γ g.Y)} (Φ : Interaction (g.site A) S)
    {r N : ℕ} {J θ : ℝ} {δ₁ δ₂ : RegionBoundaryEdge Γ g.Y → ℕ}
    (hA : ∀ e : RegionBoundaryEdge Γ g.Y, 0 < A.bondDim e.val)
    (hd : Φ.hamiltonian.IsHermitian)
    (hg : (openRegionCoefficientMatrix A g.Y)ᴴ * openRegionCoefficientMatrix A g.Y =
      exp Φ.hamiltonian * exp Φ.hamiltonian)
    (h₁ : Levels Φ (g.boundary A).left (g.boundary A).right δ₁ r N J)
    (h₂ : Levels Φ (g.boundary A).right (g.boundary A).left δ₂ r N J)
    (hsep : Disjoint (zone δ₁ (N * r)) (zone δ₂ (N * r)))
    (hr : 0 < r) (hN : 0 < N) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    g.HasFactorization A (localityConstant r J θ * θ ^ N) := by
  let x := (g.middleBoundary A) (fun e ↦ ⟨0, hA e⟩)
  let : Nonempty (g.L A) := ⟨x.1⟩
  let : Nonempty (g.E A) := ⟨x.2.1⟩
  let : Nonempty (g.R A) := ⟨x.2.2⟩
  exact (g.boundary A).factorization_of_levels Φ (g.hasGram A hd hg)
    hd h₁ h₂ hsep hr hN hθ hθ1

/-- Gram matrices with exponentially weighted support growth give an
exponentially accurate product on the common virtual boundary. -/
theorem factorization_of_expansions {ι : Type*} [Fintype ι]
    {S : ι → Finset (RegionBoundaryEdge Γ g.Y)} (Φ : Interaction (g.site A) S)
    {D F : Finset (RegionBoundaryEdge Γ g.Y)} {N : ℕ} {K μ : ℝ}
    (hA : ∀ e : RegionBoundaryEdge Γ g.Y, 0 < A.bondDim e.val)
    (hd : Φ.hamiltonian.IsHermitian)
    (hg : (openRegionCoefficientMatrix A g.Y)ᴴ * openRegionCoefficientMatrix A g.Y =
      exp Φ.hamiltonian * exp Φ.hamiltonian)
    (h₁ : CutExpansion Φ (g.boundary A).left (g.boundary A).right D N K μ)
    (h₂ : CutExpansion Φ (g.boundary A).right (g.boundary A).left F N K μ)
    (hsep : Disjoint D F) (hμ : 0 ≤ μ) :
    g.HasFactorization A (decayConstant K * Real.exp (-μ * N)) := by
  let x := (g.middleBoundary A) (fun e ↦ ⟨0, hA e⟩)
  let : Nonempty (g.L A) := ⟨x.1⟩
  let : Nonempty (g.E A) := ⟨x.2.1⟩
  let : Nonempty (g.R A) := ⟨x.2.2⟩
  exact (g.boundary A).factorization_of_expansions Φ (g.hasGram A hd hg) hd h₁ h₂ hsep hμ

end TNLean.PEPS.Overlap.Triplet
