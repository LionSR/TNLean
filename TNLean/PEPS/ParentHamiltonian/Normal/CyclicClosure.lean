/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Normal.RegionGluing
import Mathlib.Tactic.Ring

/-!
# Closing a cyclic arrangement of regions

Let a region be divided into \(N\ge3\) consecutive levels, where the last level may again be
joined to the first. If a vector satisfies the conditions of the \(N\) regions obtained by removing
one level, and the regions obtained by removing two cyclically consecutive levels are injective,
then the vector satisfies the condition of the whole region (`satisfiesRegionCondition_of_levels`).

Source: CPGSV21, arXiv:2011.12127, Section IV.C, lines 2076--2095, where the closing of the
boundaries is said to follow from a similar argument. The proof here is a reconstruction. Let
\(X_k\) be a boundary coefficient of the region without level \(k\). Removing the levels \(k\) and
\(k+1\) leaves an injective region, which gives a relation between \(X_k\) and \(X_{k+1}\).
Following these relations from the first level to the last compares \(X_0\) with \(X_{N-1}\) while
the bonds joining the last level to the first keep separate labels, which is what
`IsBoundaryCoefficient.satisfiesRegionCondition_union` needs. The matrix argument that moves the cut
around a ring is not used.
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}

/-- The consecutive levels \(i,\dots,j-1\) of a region sorted into levels. -/
def levels (W : Finset V) (c : V → ℕ) (i j : ℕ) : Finset V :=
  W.filter fun v => i ≤ c v ∧ c v < j

set_option hygiene false in
/-- Decides the position of a bond relative to groups of levels. -/
local macro "level_bonds" : tactic => `(tactic|
  (intro e he
   have h₁ := hc e.val.1
   have h₂ := hc e.val.2
   simp only [levels, crossingBonds, regionIncidentBonds, regionBoundaryBonds,
     ManyBody.IsRegionBoundaryEdge, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
     Finset.mem_filter] at he h₁ h₂ ⊢
   grind))

open scoped Classical in
/-- **Closure of a cyclic arrangement.** Let a region \(W\) be divided into \(N\ge3\) levels.
Suppose that a vector satisfies the condition of \(W\) without any one level, that \(W\) without
any two cyclically consecutive levels is injective, and that \(W\) without the first level is
injective. Then the vector satisfies the condition of \(W\). -/
theorem satisfiesRegionCondition_of_levels {A : Tensor Γ d} {W : Finset V} {c : V → ℕ} {N : ℕ}
    {ψ : (V → Fin d) → ℂ} (hpos : ∀ e, 0 < A.bondDim e) (hN : 3 ≤ N) (hc : ∀ v ∈ W, c v < N)
    (hcond : ∀ k < N, SatisfiesRegionCondition A (W.filter fun v => c v ≠ k) ψ)
    (hinj : ∀ k, k + 1 < N →
      RegionBlockedTensorInjective A (W.filter fun v => c v ≠ k ∧ c v ≠ k + 1))
    (hinj' : RegionBlockedTensorInjective A (levels W c 1 (N - 1)))
    (hinj₀ : RegionBlockedTensorInjective A (levels W c 1 N)) :
    SatisfiesRegionCondition A W ψ := by
  choose X hX using fun k : ℕ => fun hk : k < N => (hcond k hk).exists_isBoundaryCoefficient hpos
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
  change RegionBlockedTensorInjective A (levels W c 1 (n + 2)) at hinj'
  have hdisj : ∀ i j k, Disjoint (levels W c i j) (levels W c j k) := fun i j k => by
    rw [Finset.disjoint_left]; simp only [levels, Finset.mem_filter]; omega
  have hunion : ∀ {i j k}, i ≤ j → j ≤ k → levels W c i j ∪ levels W c j k = levels W c i k := by
    intro i j k hij hjk
    ext v; simp only [levels, Finset.mem_union, Finset.mem_filter]; grind
  have hX' : ∀ k (hk : k < n + 3) {R : Finset V}, R = (W.filter fun v => c v ≠ k) →
      IsBoundaryCoefficient A R ψ (X k hk) := fun k hk R h => h ▸ hX k hk
  have hmerge : ∀ i j k, i ≤ j → j ≤ k → ∀ σ,
      AverageEq (crossingBonds Γ (levels W c i j) (levels W c j k))
        (fun ζ => regionGlobalWeight A (levels W c i k) ζ σ)
        fun ζ => regionGlobalWeight A (levels W c i j) ζ σ *
          regionGlobalWeight A (levels W c j k) ζ σ := fun i j k hij hjk σ => by
    have h := averageEq_regionGlobalWeight_union A (hdisj i j k) σ
    rwa [hunion hij hjk] at h
  -- moving the coefficient from one level to the next
  have hstep : ∀ k (hk : k + 1 < n + 3) σ, AverageEq
      (regionIncidentBonds Γ (levels W c k (k + 2)) \
        regionBoundaryBonds Γ (W.filter fun v => c v ≠ k ∧ c v ≠ k + 1))
      (fun ζ => X k (by omega) ζ σ * regionGlobalWeight A (levels W c (k + 1) (k + 2)) ζ σ)
      fun ζ => X (k + 1) hk ζ σ * regionGlobalWeight A (levels W c k (k + 1)) ζ σ := by
    intro k hk σ
    have h := IsBoundaryCoefficient.averageEq (R := levels W c (k + 1) (k + 2))
      (S := levels W c k (k + 1)) (hX' k (by omega) ?_) (hX' (k + 1) hk ?_) (hinj k hk) hpos
      ?_ ?_ σ
    · rwa [Finset.union_comm, hunion (by omega) (by omega)] at h
    · ext v; simp only [levels, Finset.mem_union, Finset.mem_filter]; grind
    · ext v; simp only [levels, Finset.mem_union, Finset.mem_filter]; grind
    · rw [Finset.disjoint_left]; simp only [levels, Finset.mem_filter]; omega
    · rw [Finset.disjoint_left]; simp only [levels, Finset.mem_filter]; omega
  -- moving the coefficient from the first level to level `k`
  have hchain : ∀ k (_ : 1 ≤ k) (hk : k ≤ n + 1) σ, AverageEq
      (regionIncidentBonds Γ (levels W c 0 (k + 1)) \
        regionBoundaryBonds Γ (levels W c (k + 1) (n + 3)))
      (fun ζ => X 0 (by omega) ζ σ * regionGlobalWeight A (levels W c 1 (k + 1)) ζ σ)
      fun ζ => regionGlobalWeight A (levels W c 0 k) ζ σ * X k (by omega) ζ σ := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base =>
      intro hk σ
      have h := hstep 0 (by omega) σ
      have hcomm : (fun ζ => regionGlobalWeight A (levels W c 0 1) ζ σ * X 1 (by omega) ζ σ) =
          fun ζ => X 1 (by omega) ζ σ * regionGlobalWeight A (levels W c 0 1) ζ σ :=
        funext fun _ => mul_comm _ _
      rw [hcomm]
      have e : (W.filter fun v => c v ≠ 0 ∧ c v ≠ 0 + 1) = levels W c (1 + 1) (n + 3) := by
        ext v; have := hc v; simp only [levels, Finset.mem_filter]; grind
      rwa [e] at h
    | succ k hk1 ih =>
      intro hk σ
      have h₁ := ((hmerge 1 (k + 1) (k + 2) (by omega) (by omega) σ).mul_left
        (h := fun ζ => X 0 (by omega) ζ σ)
        (((hX 0 (by omega)).bonds σ).mono (by level_bonds))).mono
        (t := regionIncidentBonds Γ (levels W c 0 (k + 2)) \
          regionBoundaryBonds Γ (levels W c (k + 2) (n + 3))) (by level_bonds)
      have h₂ := ((ih (by omega) σ).mul_left
        (h := fun ζ => regionGlobalWeight A (levels W c (k + 1) (k + 2)) ζ σ)
        ((dependsOn_regionGlobalWeight A _ σ).mono (by level_bonds))).mono
        (t := regionIncidentBonds Γ (levels W c 0 (k + 2)) \
          regionBoundaryBonds Γ (levels W c (k + 2) (n + 3))) (by level_bonds)
      have h₃ := ((hstep k (by omega) σ).mul_left
        (h := fun ζ => regionGlobalWeight A (levels W c 0 k) ζ σ)
        ((dependsOn_regionGlobalWeight A _ σ).mono (by level_bonds))).mono
        (t := regionIncidentBonds Γ (levels W c 0 (k + 2)) \
          regionBoundaryBonds Γ (levels W c (k + 2) (n + 3))) (by level_bonds)
      have h₄ := ((hmerge 0 k (k + 1) (by omega) (by omega) σ).mul_left
        (h := fun ζ => X (k + 1) (by omega) ζ σ)
        (((hX (k + 1) (by omega)).bonds σ).mono (by level_bonds))).mono
        (t := regionIncidentBonds Γ (levels W c 0 (k + 2)) \
          regionBoundaryBonds Γ (levels W c (k + 2) (n + 3))) (by level_bonds)
      refine (h₁.trans (h₂.congr (fun ζ => ?_) fun ζ => ?_)).trans
        (h₃.trans (h₄.symm.congr (fun ζ => ?_) fun ζ => ?_)) <;> ring
  -- the first and the last level
  have eW : levels W c 0 1 ∪ (levels W c (n + 2) (n + 3) ∪ levels W c 1 (n + 2)) = W := by
    ext v; have := hc v; simp only [levels, Finset.mem_union, Finset.mem_filter]; grind
  have e₀ : levels W c (n + 2) (n + 3) ∪ levels W c 1 (n + 2) = levels W c 1 (n + 3) := by
    rw [Finset.union_comm, hunion (by omega) (by omega)]
  have hX₀ : IsBoundaryCoefficient A (levels W c (n + 2) (n + 3) ∪ levels W c 1 (n + 2)) ψ
      (X 0 (by omega)) := hX' 0 (by omega) (by
    ext v; have := hc v; simp only [levels, Finset.mem_union, Finset.mem_filter]; grind)
  have hXl : IsBoundaryCoefficient A (levels W c 0 1 ∪ levels W c 1 (n + 2)) ψ
      (X (n + 2) (by omega)) := hX' (n + 2) (by omega) (by
    ext v; have := hc v; simp only [levels, Finset.mem_union, Finset.mem_filter]; grind)
  rw [← eW]
  refine hX₀.satisfiesRegionCondition_union hXl.bonds hXl.sites (hdisj 1 (n + 2) (n + 3)).symm
    (hdisj 0 1 (n + 2)) ?_ (by rwa [e₀]) hpos fun ζ₀ ξ σ => ?_
  · rw [Finset.disjoint_left]; simp only [levels, Finset.mem_filter]; omega
  refine hinj'.averageEq hpos
    (f := fun ζ σ => X 0 (by omega) ((crossingBonds Γ (levels W c (n + 2) (n + 3))
      (levels W c 0 1)).piecewise ζ₀ ζ) σ * regionGlobalWeight A (levels W c (n + 2) (n + 3))
        ((crossingBonds Γ (levels W c (n + 2) (n + 3)) (levels W c 0 1)).piecewise ξ ζ) σ)
    (g := fun ζ σ => regionGlobalWeight A (levels W c 0 1)
      ((crossingBonds Γ (levels W c (n + 2) (n + 3)) (levels W c 0 1)).piecewise ζ₀ ζ) σ *
        X (n + 2) (by omega)
          ((crossingBonds Γ (levels W c (n + 2) (n + 3)) (levels W c 0 1)).piecewise ξ ζ) σ)
    (fun ζ σ τ h => ?_) (fun ζ σ τ h => ?_) (fun σ => ?_) σ
  · refine congrArg₂ _ (hX₀.sites _ fun v hv => h v fun hv' => hv ?_)
      (regionGlobalWeight_dependsOn_sites A _ _ fun v hv => h v ?_)
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ hv')
    · exact Finset.disjoint_right.mp (hdisj 1 (n + 2) (n + 3)) hv
  · refine congrArg₂ _ (regionGlobalWeight_dependsOn_sites A _ _ fun v hv => h v ?_)
      (hXl.sites _ fun v hv => h v fun hv' => hv ?_)
    · exact Finset.disjoint_left.mp (hdisj 0 1 (n + 2)) hv
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ hv')
  · set b := crossingBonds Γ (levels W c (n + 2) (n + 3)) (levels W c 0 1) with hb
    have h₁ := (((hchain (n + 1) (by omega) le_rfl σ).prescribe (t := b)
      (Set.disjoint_left.mpr (by rw [hb]; level_bonds)) ζ₀).mul_left
      (h := fun ζ => regionGlobalWeight A (levels W c (n + 2) (n + 3)) (b.piecewise ξ ζ) σ)
      ((dependsOn_prescribe (dependsOn_regionGlobalWeight A _ σ) ξ).mono
        (by rw [hb]; level_bonds))).sum_eq
    have h₂ := (((hstep (n + 1) (by omega) σ).prescribe (t := b)
      (Set.disjoint_left.mpr (by rw [hb]; level_bonds)) ξ).mul_left
      (h := fun ζ => regionGlobalWeight A (levels W c 0 (n + 1)) (b.piecewise ζ₀ ζ) σ)
      ((dependsOn_prescribe (dependsOn_regionGlobalWeight A _ σ) ζ₀).mono
        (by rw [hb]; level_bonds))).sum_eq
    have h₃ := (((hmerge 0 (n + 1) (n + 2) (by omega) (by omega) σ).prescribe (t := b)
      (Set.disjoint_left.mpr (by rw [hb]; level_bonds)) ζ₀).mul_left
      (h := fun ζ => X (n + 2) (by omega) (b.piecewise ξ ζ) σ)
      ((dependsOn_prescribe ((hX (n + 2) (by omega)).bonds σ) ξ).mono
        (by rw [hb]; level_bonds))).sum_eq
    have h₄ := (((hmerge 0 1 (n + 2) (by omega) (by omega) σ).prescribe (t := b)
      (Set.disjoint_left.mpr (by rw [hb]; level_bonds)) ζ₀).mul_left
      (h := fun ζ => X (n + 2) (by omega) (b.piecewise ξ ζ) σ)
      ((dependsOn_prescribe ((hX (n + 2) (by omega)).bonds σ) ξ).mono
        (by rw [hb]; level_bonds))).sum_eq
    have hM : ∀ κ ζ, regionGlobalWeight A (levels W c 1 (n + 2)) (b.piecewise κ ζ) σ =
        regionGlobalWeight A (levels W c 1 (n + 2)) ζ σ :=
      prescribe_eq_self (dependsOn_regionGlobalWeight A _ σ) (by rw [hb]; level_bonds)
    have hw : ∀ κ ζ, regionGlobalWeight A (levels W c (n + 1) (n + 2)) (b.piecewise κ ζ) σ =
        regionGlobalWeight A (levels W c (n + 1) (n + 2)) ζ σ :=
      prescribe_eq_self (dependsOn_regionGlobalWeight A _ σ) (by rw [hb]; level_bonds)
    have hXn : ∀ κ ζ, X (n + 1) (by omega) (b.piecewise κ ζ) σ = X (n + 1) (by omega) ζ σ :=
      prescribe_eq_self ((hX (n + 1) (by omega)).bonds σ) (by rw [hb]; level_bonds)
    simp only [hM, hw, hXn] at h₁ h₂ h₃ h₄
    calc _ = _ := Finset.sum_congr rfl fun ζ _ => by ring
      _ = _ := h₁
      _ = _ := Finset.sum_congr rfl fun ζ _ => by ring
      _ = _ := h₂
      _ = _ := Finset.sum_congr rfl fun ζ _ => by ring
      _ = _ := h₃.symm
      _ = _ := h₄
      _ = _ := Finset.sum_congr rfl fun ζ _ => by ring

end TNLean.PEPS
