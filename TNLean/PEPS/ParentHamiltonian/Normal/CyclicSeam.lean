/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Normal.CyclicClosure
public import TNLean.PEPS.ParentHamiltonian.Normal.OpenedRegion
public import TNLean.PEPS.ParentHamiltonian.Normal.SeamComparison
import Mathlib.Tactic.Ring

/-!
# Closing a cyclic arrangement of regions cut open at every seam

Let a region \(W\) be divided into \(N\ge3\) levels that are joined cyclically. If a vector
satisfies the condition of \(W\) cut open between levels \(k-1\) and \(k\) for
every \(k\), and \(W\) without any one level is injective, then it satisfies the condition of \(W\)
with all bonds contracted (`satisfiesRegionCondition_of_seams`).

Source: CPGSV21, arXiv:2011.12127, Section IV.C, closing of the boundaries, lines 2076--2095. For
matrix product states this is the ring of length \(L_0+1\), where the boundary matrices at
consecutive cuts satisfy \(X_kA^i=A^iX_{k+1}\). The proof composes these relations through all
levels but one (`averageEq_seam_chain`). The composed word is injective, so \(X_0\) is a scalar.
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}

/-- The bonds joining the level before `k` to level `k`, cyclically. -/
def levelSeam (Γ : SimpleGraph V) (W : Finset V) (c : V → ℕ) (N k : ℕ) : Set (Edge Γ) :=
  {e | (e.val.1 ∈ W ∧ e.val.2 ∈ W) ∧
    ((c e.val.2 = k ∧ (c e.val.1 + 1 = k ∨ (k = 0 ∧ c e.val.1 + 1 = N))) ∨
      (c e.val.1 = k ∧ (c e.val.2 + 1 = k ∨ (k = 0 ∧ c e.val.2 + 1 = N))))}

set_option hygiene false in
/-- Decides the position of a bond relative to groups of levels. -/
local macro "seam_bonds" : tactic => `(tactic|
  (intro e he
   have h₁ := hc e.val.1
   have h₂ := hc e.val.2
   have h₃ := hadj e.val.1 e.val.2
   have h₄ := e.property.2
   simp only [levels, levelSeam, crossingBonds, regionIncidentBonds, regionBoundaryBonds,
     regionInternalBonds, ManyBody.IsRegionBoundaryEdge, Set.mem_compl_iff, Set.mem_sdiff,
     Set.mem_union, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_sdiff] at he h₁ h₂ h₃ h₄ ⊢
   grind))

set_option hygiene false in
/-- `seam_bonds` after unfolding the local abbreviations. -/
local macro "seam_bonds'" : tactic => `(tactic| ((try simp only [q, J] at *); seam_bonds))

open scoped Classical in
/-- The vector as a contraction of its coefficient at the seam `k`, with level `k` attached
first. -/
private theorem sum_eq_seam {A : Tensor Γ d} {W : Finset V} {c : V → ℕ} {N : ℕ}
    {ψ : (V → Fin d) → ℂ} {X : ∀ k < N, VirtualConfig A → VirtualConfig A → (V → Fin d) → ℂ}
    (hX : ∀ k (hk : k < N), IsOpenedCoefficient A W (levels W c k (k + 1)) (levelSeam Γ W c N k) ψ
      (X k hk)) (hN : 3 ≤ N) (k : ℕ) (hk : k < N) (σ : V → Fin d) :
    ψ σ = ∑ ζ, (∑ ξ, X k hk ζ ξ σ * regionGlobalWeight A (levels W c k (k + 1))
        ((levelSeam Γ W c N k).piecewise ξ ζ) σ) *
      regionGlobalWeight A (W.filter fun v => c v ≠ k) ζ σ := by
  have e : W \ levels W c k (k + 1) = W.filter fun v => c v ≠ k := by
    ext v; simp only [levels, Finset.mem_sdiff, Finset.mem_filter]; grind
  rw [(hX k hk).sum_eq_of_split subset_rfl (Finset.filter_subset _ _) (by
    intro e he
    simp only [levels, levelSeam, crossingBonds, Set.mem_ofPred_eq, Finset.mem_filter,
      Finset.mem_sdiff] at he ⊢
    grind)
    (fun v hv hv' => absurd hv hv') σ, e]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun ξ _ => (mul_assoc _ _ _).symm

open scoped Classical in
/-- The vector as a contraction of its coefficient at the seam `k + 1`, with level `k` attached
first. -/
private theorem sum_eq_seam_succ {A : Tensor Γ d} {W : Finset V} {c : V → ℕ} {N : ℕ}
    {ψ : (V → Fin d) → ℂ} {X : ∀ k < N, VirtualConfig A → VirtualConfig A → (V → Fin d) → ℂ}
    (hX : ∀ k (hk : k < N), IsOpenedCoefficient A W (levels W c k (k + 1)) (levelSeam Γ W c N k) ψ
      (X k hk))
    (hN : 3 ≤ N) (hc : ∀ v ∈ W, c v < N)
    (hadj : ∀ u v, Γ.Adj u v → u ∈ W → v ∈ W → c u = c v ∨ c u + 1 = c v ∨ c v + 1 = c u ∨
      (c u = 0 ∧ c v + 1 = N) ∨ (c v = 0 ∧ c u + 1 = N)) (k : ℕ) (hk : k + 1 < N) (σ : V → Fin d) :
    ψ σ = ∑ ζ, (∑ ξ, X (k + 1) hk ((levelSeam Γ W c N (k + 1)).piecewise ξ ζ) ζ σ *
        regionGlobalWeight A (levels W c k (k + 1))
          ((levelSeam Γ W c N (k + 1)).piecewise ξ ζ) σ) *
      regionGlobalWeight A (W.filter fun v => c v ≠ k) ζ σ := by
  let q := levelSeam Γ W c N
  have e : W \ (W.filter fun v => c v ≠ k) = levels W c k (k + 1) := by
    ext v; simp only [levels, Finset.mem_sdiff, Finset.mem_filter]; grind
  rw [(hX (k + 1) hk).sum_eq_of_split (D := W.filter fun v => c v ≠ k)
    (fun v hv => by simp only [levels, Finset.mem_filter] at hv ⊢; grind)
    (Finset.filter_subset _ _) (by rw [e]; seam_bonds)
    (fun v hv hv' e he => by
      simp only [levels, levelSeam, Finset.mem_filter, Set.mem_ofPred_eq] at hv hv' he
      grind) σ, e, sum_sum_exchange (q (k + 1))]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have h₁ : X (k + 1) hk ((q (k + 1)).piecewise ξ ζ) ((q (k + 1)).piecewise ζ ξ) σ =
      X (k + 1) hk ((q (k + 1)).piecewise ξ ζ) ζ σ :=
    (hX (k + 1) hk).seam _ σ fun e he => by simp [q, he]
  have h₂ : (q (k + 1)).piecewise ((q (k + 1)).piecewise ζ ξ)
      ((q (k + 1)).piecewise ξ ζ) = ζ := by
    funext e; by_cases he : e ∈ q (k + 1) <;> simp [he]
  change X (k + 1) hk _ _ σ * (regionGlobalWeight A _ ((q (k + 1)).piecewise _ _) σ * _) = _
  rw [h₁, h₂]
  change _ = X (k + 1) hk _ _ σ * regionGlobalWeight A (levels W c k (k + 1)) _ σ * _
  ring

open scoped Classical in
/-- **One transport step.** The coefficients at consecutive seams, contracted with the level between
them, agree. This is \(X_kA^i=A^iX_{k+1}\) for matrix product states. -/
private theorem averageEq_seam_step {A : Tensor Γ d} {W : Finset V} {c : V → ℕ} {N : ℕ}
    {ψ : (V → Fin d) → ℂ} {X : ∀ k < N, VirtualConfig A → VirtualConfig A → (V → Fin d) → ℂ}
    (hX : ∀ k (hk : k < N), IsOpenedCoefficient A W (levels W c k (k + 1)) (levelSeam Γ W c N k) ψ
      (X k hk))
    (hpos : ∀ e, 0 < A.bondDim e) (hN : 3 ≤ N) (hc : ∀ v ∈ W, c v < N)
    (hadj : ∀ u v, Γ.Adj u v → u ∈ W → v ∈ W → c u = c v ∨ c u + 1 = c v ∨ c v + 1 = c u ∨
      (c u = 0 ∧ c v + 1 = N) ∨ (c v = 0 ∧ c u + 1 = N))
    (hinj : ∀ k < N, RegionBlockedTensorInjective A (W.filter fun v => c v ≠ k))
    (k : ℕ) (hk : k + 1 < N) (σ : V → Fin d) : AverageEq
      (regionBoundaryBonds Γ W ∩ regionIncidentBonds Γ (levels W c k (k + 1)))
      (fun ζ => ∑ ξ, X k (by omega) ζ ξ σ * regionGlobalWeight A (levels W c k (k + 1))
        ((levelSeam Γ W c N k).piecewise ξ ζ) σ)
      fun ζ => ∑ ξ, X (k + 1) hk ((levelSeam Γ W c N (k + 1)).piecewise ξ ζ) ζ σ *
        regionGlobalWeight A (levels W c k (k + 1))
          ((levelSeam Γ W c N (k + 1)).piecewise ξ ζ) σ := by
  let q := levelSeam Γ W c N
  let J : ℕ → Set (Edge Γ) := fun k =>
    regionBoundaryBonds Γ W ∩ regionIncidentBonds Γ (levels W c 0 k) ∪
      regionInternalBonds Γ (levels W c 0 k)
  let w : ℕ → ℕ → VirtualConfig A → (V → Fin d) → ℂ := fun i j =>
    regionGlobalWeight A (levels W c i j)
  have hsite : ∀ ζ, DependsOn (w k (k + 1) ζ) ((W.filter fun v => c v ≠ k : Finset V) : Set V)ᶜ :=
    fun ζ => (regionGlobalWeight_dependsOn_sites A _ ζ).mono fun v hv hv' => by
      simp only [levels, Finset.coe_filter, Set.mem_ofPred_eq] at hv hv'; omega
  have hsite' : (W : Set V)ᶜ ⊆ ((W.filter fun v => c v ≠ k : Finset V) : Set V)ᶜ :=
    Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  refine ((hinj k (by omega)).averageEq hpos (fun ζ σ τ h => ?_) (fun ζ σ τ h => ?_)
    (fun σ => (sum_eq_seam hX hN k (by omega) σ).symm.trans
      (sum_eq_seam_succ hX hN hc hadj k hk σ)) σ).of_dependsOn
    (u := regionBoundaryBonds Γ W ∪ q k ∪ q (k + 1) ∪
      regionBoundaryBonds Γ (levels W c k (k + 1)))
    (fun ζ ζ' h => ?_) (fun ζ ζ' h => ?_) ?_
  · exact Finset.sum_congr rfl fun ξ _ => congrArg₂ _
      ((hX k _).sites ζ ξ fun v hv => h v (hsite' hv)) (hsite _ h)
  · exact Finset.sum_congr rfl fun ξ _ => congrArg₂ _
      ((hX (k + 1) _).sites _ _ fun v hv => h v (hsite' hv)) (hsite _ h)
  · refine Finset.sum_congr rfl fun ξ _ => congrArg₂ _
      ((hX k _).bonds ξ σ fun e he => h e ?_)
      (dependsOn_prescribe (t := q k) (dependsOn_regionGlobalWeight A _ σ) ξ fun e he =>
        h e (Or.inr he.1))
    rcases he with he | he
    exacts [Or.inl (Or.inl (Or.inl he)), Or.inl (Or.inl (Or.inr he))]
  · refine Finset.sum_congr rfl fun ξ _ => congrArg₂ _
      ((dependsOn_prescribe (t := q (k + 1)) ((hX (k + 1) hk).bonds ζ σ) ξ fun e he =>
        h e ?_).trans ((hX (k + 1) hk).seam _ σ fun e he => h e (Or.inl (Or.inr he))))
      (dependsOn_prescribe (t := q (k + 1)) (dependsOn_regionGlobalWeight A _ σ) ξ fun e he =>
        h e (Or.inr he.1))
    rcases he.1 with he | he
    exacts [Or.inl (Or.inl (Or.inl he)), Or.inl (Or.inr he)]
  · clear hX X
    seam_bonds'

open scoped Classical in
/-- **Transport through several levels.** The coefficients at the seams `0` and `k`, contracted with
the levels between them, agree. -/
private theorem averageEq_seam_chain {A : Tensor Γ d} {W : Finset V} {c : V → ℕ} {N : ℕ}
    {ψ : (V → Fin d) → ℂ} {X : ∀ k < N, VirtualConfig A → VirtualConfig A → (V → Fin d) → ℂ}
    (hX : ∀ k (hk : k < N), IsOpenedCoefficient A W (levels W c k (k + 1)) (levelSeam Γ W c N k) ψ
      (X k hk))
    (hpos : ∀ e, 0 < A.bondDim e) (hN : 3 ≤ N) (hc : ∀ v ∈ W, c v < N)
    (hadj : ∀ u v, Γ.Adj u v → u ∈ W → v ∈ W → c u = c v ∨ c u + 1 = c v ∨ c v + 1 = c u ∨
      (c u = 0 ∧ c v + 1 = N) ∨ (c v = 0 ∧ c u + 1 = N))
    (hinj : ∀ k < N, RegionBlockedTensorInjective A (W.filter fun v => c v ≠ k))
    (k : ℕ) (hk1 : 1 ≤ k) (hk : k < N) (σ : V → Fin d) : AverageEq
      (regionBoundaryBonds Γ W ∩ regionIncidentBonds Γ (levels W c 0 k) ∪
        regionInternalBonds Γ (levels W c 0 k))
      (fun ζ => ∑ ξ, X 0 (by omega) ζ ξ σ * regionGlobalWeight A (levels W c 0 k)
        ((levelSeam Γ W c N 0).piecewise ξ ζ) σ)
      fun ζ => ∑ ξ, X k hk ((levelSeam Γ W c N k).piecewise ξ ζ) ζ σ *
        regionGlobalWeight A (levels W c 0 k) ((levelSeam Γ W c N k).piecewise ξ ζ) σ := by
  let q := levelSeam Γ W c N
  let J : ℕ → Set (Edge Γ) := fun k =>
    regionBoundaryBonds Γ W ∩ regionIncidentBonds Γ (levels W c 0 k) ∪
      regionInternalBonds Γ (levels W c 0 k)
  let w : ℕ → ℕ → VirtualConfig A → (V → Fin d) → ℂ := fun i j =>
    regionGlobalWeight A (levels W c i j)
  have hstep := averageEq_seam_step hX hpos hN hc hadj hinj
  revert σ hk
  induction k, hk1 using Nat.le_induction with
  | base => exact fun hk σ => (hstep 0 hk σ).mono (Set.subset_union_left)
  | succ k hk1 ih =>
    intro hk σ
    have hd : Disjoint (levels W c 0 k) (levels W c k (k + 1)) := by
      rw [Finset.disjoint_left]; simp only [levels, Finset.mem_filter]; omega
    have hu : levels W c 0 k ∪ levels W c k (k + 1) = levels W c 0 (k + 1) := by
      ext v; simp only [levels, Finset.mem_union, Finset.mem_filter]; grind
    have hmerge := averageEq_regionGlobalWeight_union A hd σ
    rw [hu] at hmerge
    have hcr : crossingBonds Γ (levels W c 0 k) (levels W c k (k + 1)) ⊆ J (k + 1) := by
      clear hstep ih hmerge hX X; seam_bonds'
    have hcrq : crossingBonds Γ (levels W c 0 k) (levels W c k (k + 1)) = q k := by
      refine Set.Subset.antisymm ?_ ?_ <;> (clear hstep ih hmerge hX X hcr; seam_bonds')
    have hq0 : Disjoint (q 0) (crossingBonds Γ (levels W c 0 k) (levels W c k (k + 1))) := by
      rw [Set.disjoint_left]; clear hstep ih hmerge hX X hcr hcrq; seam_bonds'
    have hq1 : Disjoint (q (k + 1))
        (crossingBonds Γ (levels W c 0 k) (levels W c k (k + 1))) := by
      rw [Set.disjoint_left]; clear hstep ih hmerge hX X hcr hcrq; seam_bonds'
    -- attach level `k` to the left side
    have h₁ : AverageEq (J (k + 1))
        (fun ζ => ∑ ξ, X 0 (by omega) ζ ξ σ * w 0 (k + 1) ((q 0).piecewise ξ ζ) σ)
        fun ζ => w k (k + 1) ζ σ *
          ∑ ξ, X 0 (by omega) ζ ξ σ * w 0 k ((q 0).piecewise ξ ζ) σ := by
      have h := AverageEq.sum fun ξ => ((hmerge.prescribe hq0 ξ).mul_left
        (h := fun ζ => X 0 (by omega) ζ ξ σ) (((hX 0 (by omega)).bonds ξ σ).mono (by
          clear hstep ih hmerge hX X hcr hcrq hq0 hq1; seam_bonds'))).mono hcr
      refine h.congr (fun ζ => rfl) fun ζ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      have h' : regionGlobalWeight A (levels W c k (k + 1)) ((q 0).piecewise ξ ζ) σ =
          w k (k + 1) ζ σ := prescribe_eq_self (dependsOn_regionGlobalWeight A _ σ) (by
        clear hstep ih hmerge hX X hcr hcrq hq0 hq1 h; seam_bonds') ξ ζ
      rw [h']
      change _ = X 0 _ ζ ξ σ * (w 0 k _ σ * _)
      ring
    have h₂ := ((ih (by omega) σ).mul_left (h := fun ζ => w k (k + 1) ζ σ)
      ((dependsOn_regionGlobalWeight A _ σ).mono (by
        clear hstep ih hmerge hX X hcr hcrq hq0 hq1 h₁; seam_bonds'))).mono
      (t := J (k + 1)) (by
        clear hstep ih hmerge hX X hcr hcrq hq0 hq1 h₁; seam_bonds')
    -- exchange the labels on the seam of level `k`
    have hw : ∀ ζ ξ : VirtualConfig A, w k (k + 1) ((q k).piecewise ζ ((q k).piecewise ξ ζ)) σ =
        w k (k + 1) ζ σ := fun ζ ξ => congrArg (w k (k + 1) · σ) (funext fun e => by
      by_cases he : e ∈ q k <;> simp [he])
    have h₃ := (bondAverage_sum_swap (q k) fun ζ ξ : VirtualConfig A =>
      X k (by omega) ζ ξ σ * w 0 k ζ σ * w k (k + 1) ((q k).piecewise ξ ζ) σ).mono
        (hcrq ▸ hcr)
    have h₄ := ((hstep k hk σ).mul_left (h := fun ζ => w 0 k ζ σ)
      ((dependsOn_regionGlobalWeight A _ σ).mono (by
        clear hstep ih hmerge hX X hcr hcrq hq0 hq1 h₁ h₂ hw h₃; seam_bonds'))).mono
      (t := J (k + 1)) (by
        clear hstep ih hmerge hX X hcr hcrq hq0 hq1 h₁ h₂ hw h₃; seam_bonds')
    -- attach level `k` to the right side
    have h₅ : AverageEq (J (k + 1))
        (fun ζ => ∑ ξ, X (k + 1) hk ((q (k + 1)).piecewise ξ ζ) ζ σ *
          w 0 (k + 1) ((q (k + 1)).piecewise ξ ζ) σ)
        fun ζ => w 0 k ζ σ * ∑ ξ, X (k + 1) hk ((q (k + 1)).piecewise ξ ζ) ζ σ *
          w k (k + 1) ((q (k + 1)).piecewise ξ ζ) σ := by
      have h := AverageEq.sum fun ξ => ((hmerge.prescribe hq1 ξ).mul_left
        (h := fun ζ => X (k + 1) hk ((q (k + 1)).piecewise ξ ζ) ζ σ) (fun ζ ζ' h =>
          (dependsOn_prescribe (t := q (k + 1)) ((hX (k + 1) hk).bonds ζ σ) ξ fun e he =>
            h e ?_).trans ((hX (k + 1) hk).seam _ σ fun e he => h e fun he' =>
              Set.disjoint_left.mp hq1 he he'))).mono hcr
      · refine h.congr (fun ζ => rfl) fun ζ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        have h' : regionGlobalWeight A (levels W c 0 k) ((q (k + 1)).piecewise ξ ζ) σ =
            w 0 k ζ σ := prescribe_eq_self (dependsOn_regionGlobalWeight A _ σ) (by
          clear hstep ih hmerge hX X hcr hcrq hq0 hq1 h h₁ h₂ hw h₃ h₄; seam_bonds') ξ ζ
        rw [h']
        change _ = X (k + 1) _ _ ζ σ * (_ * w k (k + 1) _ σ)
        ring
      · revert e; clear hstep ih hmerge hX hcr hcrq hq0 hq1 h₁ h₂ hw h₃ h₄; seam_bonds'
    have h₃' : AverageEq (J (k + 1))
        (fun ζ => w k (k + 1) ζ σ *
          ∑ ξ, X k (by omega) ((q k).piecewise ξ ζ) ζ σ * w 0 k ((q k).piecewise ξ ζ) σ)
        fun ζ => w 0 k ζ σ *
          ∑ ξ, X k (by omega) ζ ξ σ * w k (k + 1) ((q k).piecewise ξ ζ) σ := by
      refine h₃.congr (fun ζ => ?_) fun ζ => ?_
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [hw]
        ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        have h' : X k (by omega) ζ ((q k).piecewise ξ ζ) σ = X k (by omega) ζ ξ σ :=
          (hX k (by omega)).seam ζ σ fun e he => by simp [q, he]
        have h'' : (q k).piecewise ((q k).piecewise ξ ζ) ζ = (q k).piecewise ξ ζ := by
          funext e; by_cases he : e ∈ q k <;> simp [he]
        rw [h', h'']
        ring
    exact (h₁.trans h₂).trans (h₃'.trans (h₄.trans h₅.symm))

open scoped Classical in
/-- **Closure of a cyclic arrangement cut open at every seam.** Let a region \(W\) be divided into
\(N\ge3\) levels such that only cyclically consecutive levels are joined, and let \(W\) without any
one level be injective. If a vector satisfies, for every \(k\), the condition of \(W\) cut open
between level \(k\) and the level before it, then it satisfies the condition of \(W\). -/
theorem satisfiesRegionCondition_of_seams {A : Tensor Γ d} {W : Finset V} {c : V → ℕ} {N : ℕ}
    {ψ : (V → Fin d) → ℂ} (hpos : ∀ e, 0 < A.bondDim e) (hN : 3 ≤ N) (hc : ∀ v ∈ W, c v < N)
    (hadj : ∀ u v, Γ.Adj u v → u ∈ W → v ∈ W → c u = c v ∨ c u + 1 = c v ∨ c v + 1 = c u ∨
      (c u = 0 ∧ c v + 1 = N) ∨ (c v = 0 ∧ c u + 1 = N))
    (hinj : ∀ k < N, RegionBlockedTensorInjective A (W.filter fun v => c v ≠ k))
    (hcond : ∀ k < N, SatisfiesOpenedRegionCondition A W (levels W c k (k + 1))
      (levelSeam Γ W c N k) ψ) :
    SatisfiesRegionCondition A W ψ := by
  choose X hX using fun k : ℕ => fun hk : k < N => (hcond k hk).exists_isOpenedCoefficient
  let q := levelSeam Γ W c N
  let J : ℕ → Set (Edge Γ) := fun k =>
    regionBoundaryBonds Γ W ∩ regionIncidentBonds Γ (levels W c 0 k) ∪
      regionInternalBonds Γ (levels W c 0 k)
  let w : ℕ → ℕ → VirtualConfig A → (V → Fin d) → ℂ := fun i j =>
    regionGlobalWeight A (levels W c i j)
  have hP := sum_eq_seam hX hN
  -- compare the coefficients at the first and at the last level
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hM : RegionBlockedTensorInjective A (levels W c 0 m) := by
    have e : levels W c 0 m = W.filter fun v => c v ≠ m := by
      ext v; have := hc v; simp only [levels, Finset.mem_filter]; grind
    rw [e]
    exact hinj m (by omega)
  have hlast := averageEq_seam_chain hX hpos hN hc hadj hinj m (by omega) (by omega)
  have hJ0 : Disjoint (q 0) (J m) := by
    rw [Set.disjoint_left]; clear hP hX X hlast; seam_bonds'
  have hJm : Disjoint (q m) (J m) := by
    rw [Set.disjoint_left]; clear hP hX X hlast hJ0; seam_bonds'
  have h0m : Disjoint (q 0) (q m) := by
    rw [Set.disjoint_left]; clear hP hX X hlast hJ0 hJm; seam_bonds'
  have hbd : regionBoundaryBonds Γ (levels W c 0 m) ⊆ J m ∪ q 0 ∪ q m := by
    clear hP hX X hlast hJ0 hJm h0m; seam_bonds'
  have hq0 : q 0 ⊆ regionBoundaryBonds Γ (levels W c 0 m) := by
    clear hP hX X hlast hJ0 hJm h0m hbd; seam_bonds'
  have hqm : q m ⊆ regionBoundaryBonds Γ (levels W c 0 m) := by
    clear hP hX X hlast hJ0 hJm h0m hbd hq0; seam_bonds'
  have hWJ : regionBoundaryBonds Γ W ∩ J m ⊆ regionBoundaryBonds Γ (levels W c 0 m) := by
    clear hP hX X hlast hJ0 hJm h0m hbd hq0 hqm; seam_bonds'
  have hWq0 : Disjoint (regionBoundaryBonds Γ W) (q 0) := by
    rw [Set.disjoint_left]; clear hP hX X hlast hJ0 hJm h0m hbd hq0 hqm hWJ; seam_bonds'
  have hWqm : Disjoint (regionBoundaryBonds Γ W) (q m) := by
    rw [Set.disjoint_left]; clear hP hX X hlast hJ0 hJm h0m hbd hq0 hqm hWJ hWq0; seam_bonds'
  rw [Set.disjoint_left] at hJ0 hJm h0m hWq0 hWqm
  have hs : (W : Set V)ᶜ ⊆ ((levels W c 0 m : Finset V) : Set V)ᶜ :=
    Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  let β : VirtualConfig A := fun e => ⟨0, hpos e⟩
  have hoff := hM.seam_offDiagonal hpos (hX 0 (by omega)).bonds (hX 0 (by omega)).seam
    (fun ζ ξ => ((hX 0 (by omega)).sites ζ ξ).mono hs) (hX m (by omega)).bonds
    (hX m (by omega)).seam (fun ζ ξ => ((hX m (by omega)).sites ζ ξ).mono hs)
    hJ0 hJm h0m hbd hq0 hqm hWJ hlast
  have hdiag := hM.seam_diagonal hpos (hX 0 (by omega)).bonds (hX 0 (by omega)).seam
    (fun ζ ξ => ((hX 0 (by omega)).sites ζ ξ).mono hs) (hX m (by omega)).bonds
    (hX m (by omega)).seam (fun ζ ξ => ((hX m (by omega)).sites ζ ξ).mono hs)
    hJ0 hJm h0m hbd hq0 hqm hWJ hlast hWqm β
  -- hence the first coefficient is a boundary coefficient of the whole region
  have hcov : levels W c 0 1 ∪ W.filter (fun v => c v ≠ 0) = W := by
    ext v; simp only [levels, Finset.mem_union, Finset.mem_filter]; grind
  have hd : Disjoint (levels W c 0 1) (W.filter fun v => c v ≠ 0) := by
    rw [Finset.disjoint_left]; simp only [levels, Finset.mem_filter]; omega
  refine satisfiesRegionCondition_of_sum hpos
    (H := fun ζ σ => agreeCount (q m) β * X m (by omega) ((q m).piecewise β ζ) β σ) (fun ζ => ζ)
    (fun ζ σ τ h => congrArg _ ((hX m _).sites _ _ h)) fun σ => ?_
  have hU := ((averageEq_regionGlobalWeight_union A hd σ).mul_left
    (h := fun ζ => agreeCount (q m) β * X m (by omega) ((q m).piecewise β ζ) β σ)
    (fun ζ ζ' h => congrArg _ ((hX m _).bonds _ σ fun e he => ?_))).sum_eq
  · rw [hcov] at hU
    rw [hP 0 (by omega) σ, hU]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    rw [← hdiag, ← mul_assoc]
    refine congrArg (· * _) ?_
    rw [agreeCount, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases h : ∀ e ∈ q 0, ξ e = ζ e
    · have e₁ : (q 0).piecewise ξ ζ = ζ := by
        funext e; by_cases he : e ∈ q 0 <;> simp [he, h]
      rw [ite_eq_left h, one_mul, e₁]
      exact congrArg (· * _) ((hX 0 (by omega)).seam ζ σ h)
    · rw [ite_eq_right h, zero_mul, zero_mul, hoff ζ ξ σ h, zero_mul]
  · by_cases h' : e ∈ q m
    · simp [h']
    · have h₁ : e ∈ regionBoundaryBonds Γ W := he.resolve_right h'
      have : e ∈ (crossingBonds Γ (levels W c 0 1) (W.filter fun v => c v ≠ 0))ᶜ := by
        intro h₂
        simp only [regionBoundaryBonds, ManyBody.IsRegionBoundaryEdge, crossingBonds, levels,
          Set.mem_ofPred_eq, Finset.mem_filter] at h₁ h₂
        tauto
      simp [h', h e this]

end TNLean.PEPS
