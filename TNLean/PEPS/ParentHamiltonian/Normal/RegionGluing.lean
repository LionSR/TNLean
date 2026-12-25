/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Normal.RegionWeight
public import TNLean.PEPS.ParentHamiltonian.Region.RegionParentInteraction
import Mathlib.Tactic.Ring

/-!
# Gluing regional ground-space conditions

Let \(A\) be a PEPS on a finite graph. A vector satisfies the condition of a region when its slices
over the region lie in the regional ground space, that is, when it is the contraction of the region
with a boundary coefficient. If \(R\) and \(R\cap S\) are injective and no bond joins
\(R\setminus S\) to \(S\setminus R\), the conditions of \(R\) and \(S\) imply that of \(R\cup S\)
(`SatisfiesRegionCondition.union`). Bonds between \(R\setminus S\) and \(S\setminus R\) are allowed
when the comparison of the two boundary coefficients holds with separate labels on these bonds
(`IsBoundaryCoefficient.satisfiesRegionCondition_union`).

Source: CPGSV21, arXiv:2011.12127, Section IV.C, lines 2048--2085: invert the common injective
region, grow it back, and invert again. The source prints the argument for matrix product states and
states that it also works in two dimensions. Here the second inversion is a projection onto the
range of the weight of \(S\setminus R\), so \(S\) itself need not be injective.
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}

/-- A vector satisfies the ground-space condition of a region when all its slices over the
region lie in the regional ground space. Source: CPGSV21, arXiv:2011.12127, lines 2003--2011. -/
def SatisfiesRegionCondition (A : Tensor Γ d) (R : Finset V) (ψ : (V → Fin d) → ℂ) : Prop :=
  ∀ τ, regionSliceMap R τ ψ ∈ regionGroundSpace A R

/-- `X` is a boundary coefficient of `ψ` on the region `R`: it depends only on the labels of the
bonds leaving `R` and on the sites outside `R`, and contracting it with the region weight gives
`ψ`. -/
structure IsBoundaryCoefficient (A : Tensor Γ d) (R : Finset V) (ψ : (V → Fin d) → ℂ)
    (X : VirtualConfig A → (V → Fin d) → ℂ) : Prop where
  bonds : ∀ σ, DependsOn (fun ζ => X ζ σ) (regionBoundaryBonds Γ R)
  sites : ∀ ζ, DependsOn (X ζ) (R : Set V)ᶜ
  sum_eq : ∀ σ, ψ σ = ∑ ζ, X ζ σ * regionGlobalWeight A R ζ σ

/-- Every vector satisfying a regional condition has a boundary coefficient. -/
theorem SatisfiesRegionCondition.exists_isBoundaryCoefficient {A : Tensor Γ d} {R : Finset V}
    {ψ : (V → Fin d) → ℂ} (hψ : SatisfiesRegionCondition A R ψ) (hpos : ∀ e, 0 < A.bondDim e) :
    ∃ X, IsBoundaryCoefficient A R ψ X := by
  classical
  obtain ⟨c, hc, hcw⟩ := exists_regionGlobalWeight_eq A R hpos
  choose y hy using fun τ => (mem_regionGroundSpace_iff A R _).mp (hψ τ)
  let N : RegionBoundaryConfig A R → ℕ := fun μ =>
    (Finset.univ.filter fun ω : VirtualConfig A => regionBoundaryLabel A R ω = μ).card
  have hN : ∀ μ, (N μ : ℂ) ≠ 0 := fun μ => by
    obtain ⟨ζ, hζ⟩ := regionBoundaryLabel_surjective A R hpos μ
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨ζ, by simp [hζ]⟩)
  refine ⟨fun β σ => y (fun w => σ w.val) (regionBoundaryLabel A R β) /
    (N (regionBoundaryLabel A R β) * c (regionBoundaryLabel A R β)), fun σ β β' h => ?_,
    fun β σ τ h => ?_, fun σ => ?_⟩
  · have : regionBoundaryLabel A R β = regionBoundaryLabel A R β' :=
      funext fun e => h _ e.property
    simp only [this]
  · have : (fun w : {w // w ∈ Finset.univ \ R} => σ w.val) = fun w => τ w.val :=
      funext fun w => h _ (Finset.mem_sdiff.mp w.property).2
    simp only [this]
  · have h := congrFun (hy fun w => σ w.val) fun w => σ w.val
    rw [openRegionMap_apply] at h
    have hσ : assembleRegionσ R (fun w => σ w.val) (fun w => σ w.val) = σ := by
      funext v; simp [assembleRegionσ]
    rw [show ψ σ = regionSliceMap R (fun w => σ w.val) ψ fun w => σ w.val from
      (congrArg ψ hσ).symm, ← h, ← Finset.sum_fiberwise Finset.univ (regionBoundaryLabel A R)]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hterm : ∀ β ∈ Finset.univ.filter fun β => regionBoundaryLabel A R β = μ,
        y (fun w => σ w.val) (regionBoundaryLabel A R β) / (N (regionBoundaryLabel A R β) *
          c (regionBoundaryLabel A R β)) * regionGlobalWeight A R β σ =
        y (fun w => σ w.val) μ / (N μ * c μ) *
          (c μ * openRegionWeight A R μ fun w => σ w.val) := by
      intro β hβ
      obtain rfl := (Finset.mem_filter.mp hβ).2
      rw [hcw]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have h₁ := hN μ
    have h₂ := hc μ
    change _ = (N μ : ℂ) * _
    field_simp

/-- A combination of region weights with coefficients depending only on the outer sites satisfies
the regional condition. -/
theorem satisfiesRegionCondition_of_sum {A : Tensor Γ d} {R : Finset V}
    {ψ : (V → Fin d) → ℂ} (hpos : ∀ e, 0 < A.bondDim e) {ι : Type*} [Fintype ι]
    {H : ι → (V → Fin d) → ℂ} (β : ι → VirtualConfig A)
    (hH : ∀ i, DependsOn (H i) (R : Set V)ᶜ)
    (h : ∀ σ, ψ σ = ∑ i, H i σ * regionGlobalWeight A R (β i) σ) :
    SatisfiesRegionCondition A R ψ := by
  classical
  obtain ⟨c, hc, hcw⟩ := exists_regionGlobalWeight_eq A R hpos
  intro τ
  by_cases hd : Nonempty (V → Fin d)
  · obtain ⟨σ₀⟩ := hd
    let ρ : V → Fin d := assembleRegionσ R (fun w => σ₀ w.val) τ
    have : regionSliceMap R τ ψ = ∑ i, (H i ρ * c (regionBoundaryLabel A R (β i))) •
        openRegionWeight A R (regionBoundaryLabel A R (β i)) := by
      funext σ
      rw [Finset.sum_apply]
      refine (h (assembleRegionσ R σ τ)).trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [hcw, Pi.smul_apply, smul_eq_mul, mul_assoc]
      refine congrArg₂ _ (hH i fun v hv => ?_) (congrArg _ (congrArg _ (funext fun w => ?_)))
      · simp [ρ, assembleRegionσ, show v ∉ R from hv]
      · exact assembleRegionσ_mem R σ τ w
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (openRegionWeight_mem_regionGroundSpace A R _)
  · have : regionSliceMap R τ ψ = 0 := funext fun σ => (hd ⟨assembleRegionσ R σ τ⟩).elim
    rw [this]
    exact zero_mem _

/-- The bonds with at least one end in a region. -/
def regionIncidentBonds (Γ : SimpleGraph V) (R : Finset V) : Set (Edge Γ) :=
  {e | e.val.1 ∈ R ∨ e.val.2 ∈ R}

/-- The weight of a union may be replaced by the product of the two weights, in an average that
includes the bonds joining the two regions. -/
theorem averageEq_regionGlobalWeight_union (A : Tensor Γ d) {R S : Finset V}
    (hRS : Disjoint R S) (σ : V → Fin d) :
    AverageEq (crossingBonds Γ R S) (fun ζ => regionGlobalWeight A (R ∪ S) ζ σ)
      fun ζ => regionGlobalWeight A R ζ σ * regionGlobalWeight A S ζ σ := by
  rw [AverageEq, ← bondAverage_crossingBonds A hRS σ, bondAverage_bondAverage, Set.union_self]

/-- An injective region determines the coefficients of its weight up to an average over the
labels of the bonds that do not leave it. -/
theorem RegionBlockedTensorInjective.averageEq {A : Tensor Γ d} {M : Finset V}
    (hM : RegionBlockedTensorInjective A M) (hpos : ∀ e, 0 < A.bondDim e)
    {f g : VirtualConfig A → (V → Fin d) → ℂ} (hf : ∀ ζ, DependsOn (f ζ) (M : Set V)ᶜ)
    (hg : ∀ ζ, DependsOn (g ζ) (M : Set V)ᶜ)
    (h : ∀ σ, ∑ ζ, f ζ σ * regionGlobalWeight A M ζ σ = ∑ ζ, g ζ σ * regionGlobalWeight A M ζ σ)
    (σ : V → Fin d) :
    AverageEq (regionBoundaryBonds Γ M)ᶜ (fun ζ => f ζ σ) fun ζ => g ζ σ := by
  have hsum : ∀ (k : VirtualConfig A → (V → Fin d) → ℂ) σ,
      ∑ ζ, bondAverage (regionBoundaryBonds Γ M)ᶜ (fun ζ => k ζ σ) ζ *
        regionGlobalWeight A M ζ σ = ∑ ζ, k ζ σ * regionGlobalWeight A M ζ σ := by
    intro k σ
    rw [← sum_bondAverage (regionBoundaryBonds Γ M)ᶜ fun ζ => k ζ σ * regionGlobalWeight A M ζ σ]
    simp only [mul_comm (k _ σ)]
    rw [bondAverage_mul ((dependsOn_regionGlobalWeight A M σ).mono (compl_compl _).ge)]
    simp only [mul_comm]
  have havg : ∀ {k : VirtualConfig A → (V → Fin d) → ℂ}, (∀ ζ, DependsOn (k ζ) (M : Set V)ᶜ) →
      ∀ ζ, DependsOn (fun σ => bondAverage (regionBoundaryBonds Γ M)ᶜ (fun ζ => k ζ σ) ζ)
        (M : Set V)ᶜ := fun hk ζ σ τ h =>
    congrArg _ (Finset.sum_congr rfl fun ω _ => hk _ h)
  funext ζ
  refine sub_eq_zero.mp (hM.eq_zero_of_sum_regionGlobalWeight hpos
    (F := fun ζ σ => bondAverage (regionBoundaryBonds Γ M)ᶜ (fun ζ => f ζ σ) ζ -
      bondAverage (regionBoundaryBonds Γ M)ᶜ (fun ζ => g ζ σ) ζ)
    (fun σ ζ ξ h' => ?_) (fun ζ σ τ h' => congrArg₂ _ (havg hf ζ h') (havg hg ζ h'))
    (fun σ => ?_) ζ σ)
  · have hd : ∀ k : VirtualConfig A → ℂ,
        DependsOn (bondAverage (regionBoundaryBonds Γ M)ᶜ k) (regionBoundaryBonds Γ M) :=
      fun k => by
      have := dependsOn_bondAverage (s := (regionBoundaryBonds Γ M)ᶜ) (dependsOn_univ k)
      rwa [← Set.compl_eq_univ_sdiff, compl_compl] at this
    exact congrArg₂ _ (hd _ h') (hd _ h')
  · simp only [sub_mul, Finset.sum_sub_distrib, hsum, h, sub_self]

/-- **Moving a boundary coefficient across an injective region.** Let \(A\), \(M\), \(C\) be
disjoint regions with \(M\) injective, and let \(X\), \(Y\) be boundary coefficients of the same
vector on \(A\cup M\) and \(C\cup M\). Then \(X w_A\) and \(Y w_C\) agree after an average over the
bonds that touch \(A\) or \(C\) and do not leave \(M\). -/
theorem IsBoundaryCoefficient.averageEq {A : Tensor Γ d} {R S M : Finset V}
    {ψ : (V → Fin d) → ℂ} {X Y : VirtualConfig A → (V → Fin d) → ℂ}
    (hX : IsBoundaryCoefficient A (R ∪ M) ψ X) (hY : IsBoundaryCoefficient A (S ∪ M) ψ Y)
    (hM : RegionBlockedTensorInjective A M) (hpos : ∀ e, 0 < A.bondDim e)
    (hRM : Disjoint R M) (hSM : Disjoint S M) (σ : V → Fin d) :
    AverageEq (regionIncidentBonds Γ (R ∪ S) \ regionBoundaryBonds Γ M)
      (fun ζ => X ζ σ * regionGlobalWeight A R ζ σ)
      fun ζ => Y ζ σ * regionGlobalWeight A S ζ σ := by
  have hsum : ∀ {T : Finset V} {Z : VirtualConfig A → (V → Fin d) → ℂ}, Disjoint T M →
      IsBoundaryCoefficient A (T ∪ M) ψ Z → ∀ σ,
      ∑ ζ, Z ζ σ * regionGlobalWeight A T ζ σ * regionGlobalWeight A M ζ σ = ψ σ := by
    intro T Z hT hZ σ
    rw [hZ.sum_eq]
    simp only [mul_assoc]
    refine ((averageEq_regionGlobalWeight_union A hT σ).mul_left
      ((hZ.bonds σ).mono ?_)).sum_eq.symm
    intro e he he'
    simp only [regionBoundaryBonds, ManyBody.IsRegionBoundaryEdge, crossingBonds,
      Set.mem_ofPred_eq, Finset.mem_union] at he he'
    tauto
  have hsites : ∀ {T : Finset V} {Z : VirtualConfig A → (V → Fin d) → ℂ}, Disjoint T M →
      IsBoundaryCoefficient A (T ∪ M) ψ Z → ∀ ζ,
      DependsOn (fun σ => Z ζ σ * regionGlobalWeight A T ζ σ) (M : Set V)ᶜ := by
    intro T Z hT hZ ζ σ τ h
    refine congrArg₂ _ (hZ.sites ζ fun v hv => h v fun hv' => hv ?_)
      (regionGlobalWeight_dependsOn_sites A T ζ fun v hv => h v ?_)
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ hv')
    · exact Finset.disjoint_left.mp hT hv
  have h := hM.averageEq hpos (hsites hRM hX) (hsites hSM hY)
    (fun σ => (hsum hRM hX σ).trans (hsum hSM hY σ).symm) σ
  have hdep : ∀ {T : Finset V} {Z : VirtualConfig A → (V → Fin d) → ℂ}, T ⊆ R ∪ S →
      IsBoundaryCoefficient A (T ∪ M) ψ Z →
      DependsOn (fun ζ => Z ζ σ * regionGlobalWeight A T ζ σ)
        (regionIncidentBonds Γ (R ∪ S) ∪ regionBoundaryBonds Γ M) := by
    intro T Z hT hZ ζ ξ h
    have hT' := fun v (hv : v ∈ T) => hT hv
    refine congrArg₂ _ (hZ.bonds σ fun e he => h e ?_)
      (dependsOn_regionGlobalWeight A T σ fun e he => h e ?_)
    all_goals
      have h₁ := hT' e.val.1
      have h₂ := hT' e.val.2
      simp only [regionBoundaryBonds, ManyBody.IsRegionBoundaryEdge, regionIncidentBonds,
        Set.mem_union, Set.mem_ofPred_eq, Finset.mem_union] at he h₁ h₂ ⊢
      tauto
  exact h.of_dependsOn (hdep Finset.subset_union_left hX) (hdep Finset.subset_union_right hY)
    fun e he he' => ⟨he.resolve_right he', he'⟩

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- The bonds joining two disjoint regions leave each of them. -/
theorem crossingBonds_subset_regionBoundaryBonds {R S : Finset V} (h : Disjoint R S) :
    crossingBonds Γ R S ⊆ regionBoundaryBonds Γ S := by
  have hd := fun v (h' : v ∈ R) => Finset.disjoint_left.mp h h'
  rintro e (h | h)
  exacts [Or.inr ⟨hd _ h.1, h.2⟩, Or.inl ⟨h.1, hd _ h.2⟩]

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- The position of the bonds of three disjoint regions relative to the bonds between the first
two, the bonds leaving the second one towards the others, and the bonds not leaving the third. -/
private theorem bond_location {R S M : Finset V} (hRM : Disjoint R M) (hSM : Disjoint S M)
    (hRS : Disjoint R S) (e : Edge Γ) :
    (e ∈ regionBoundaryBonds Γ (R ∪ M) → (e ∈ crossingBonds Γ R S → e ∈ crossingBonds Γ S (R ∪ M)) ∧
      (e ∈ crossingBonds Γ S (R ∪ M) → e ∉ crossingBonds Γ R S → e ∈ regionBoundaryBonds Γ M)) ∧
    (e ∈ regionBoundaryBonds Γ R → (e ∈ crossingBonds Γ R S ↔ e ∈ crossingBonds Γ S (R ∪ M))) ∧
    (e ∈ regionBoundaryBonds Γ S → (e ∈ crossingBonds Γ R S → e ∈ crossingBonds Γ S (R ∪ M)) ∧
      (e ∈ crossingBonds Γ S (R ∪ M) → e ∉ crossingBonds Γ R S → e ∈ regionBoundaryBonds Γ M) ∧
      (e ∉ crossingBonds Γ S (R ∪ M) → e ∉ regionBoundaryBonds Γ M)) ∧
    (e ∈ regionBoundaryBonds Γ (S ∪ M) →
      (e ∈ crossingBonds Γ R S ↔ e ∈ crossingBonds Γ S (R ∪ M))) := by
  rw [Finset.disjoint_left] at hRM hSM hRS
  have h₁ := @hRM e.val.1
  have h₂ := @hRM e.val.2
  have h₃ := @hSM e.val.1
  have h₄ := @hSM e.val.2
  have h₅ := @hRS e.val.1
  have h₆ := @hRS e.val.2
  clear hRM hSM hRS
  simp only [regionBoundaryBonds, ManyBody.IsRegionBoundaryEdge, crossingBonds,
    Set.mem_ofPred_eq, Finset.mem_union]
  grind

open scoped Classical in
/-- **Closing three regions.** Let \(A\), \(M\), \(C\) be disjoint regions, let \(X\) be a boundary
coefficient on \(A\cup M\), and suppose that \(X w_A\) and \(w_C Y\) agree after an average over the
bonds that do not leave \(M\), even when the labels of the bonds between \(A\) and \(C\) are
prescribed separately in the two factors. If \(A\cup M\) is injective, then \(X\) is a combination
of the weights \(w_C\), and the vector satisfies the condition of \(A\cup M\cup C\). -/
theorem IsBoundaryCoefficient.satisfiesRegionCondition_union {A : Tensor Γ d} {R S M : Finset V}
    {ψ : (V → Fin d) → ℂ} {X Y : VirtualConfig A → (V → Fin d) → ℂ}
    (hX : IsBoundaryCoefficient A (R ∪ M) ψ X)
    (hYb : ∀ σ, DependsOn (fun ζ => Y ζ σ) (regionBoundaryBonds Γ (S ∪ M)))
    (hYs : ∀ ζ, DependsOn (Y ζ) ((S ∪ M : Finset V) : Set V)ᶜ)
    (hRM : Disjoint R M) (hSM : Disjoint S M) (hRS : Disjoint R S)
    (hinj : RegionBlockedTensorInjective A (R ∪ M)) (hpos : ∀ e, 0 < A.bondDim e)
    (h : ∀ ζ₀ ξ σ, AverageEq (regionBoundaryBonds Γ M)ᶜ
      (fun ζ => X ((crossingBonds Γ R S).piecewise ζ₀ ζ) σ *
        regionGlobalWeight A R ((crossingBonds Γ R S).piecewise ξ ζ) σ)
      fun ζ => regionGlobalWeight A S ((crossingBonds Γ R S).piecewise ζ₀ ζ) σ *
        Y ((crossingBonds Γ R S).piecewise ξ ζ) σ) :
    SatisfiesRegionCondition A (S ∪ (R ∪ M)) ψ := by
  have dRS := fun v (h : v ∈ R) => Finset.disjoint_left.mp hRS h
  have loc := bond_location hRM hSM hRS (Γ := Γ)
  have hqP : crossingBonds Γ S (R ∪ M) ⊆ regionBoundaryBonds Γ (R ∪ M) :=
    crossingBonds_subset_regionBoundaryBonds (Finset.disjoint_union_right.mpr ⟨hRS.symm, hSM⟩)
  obtain ⟨Z, hZb, hZs, hD⟩ := exists_sub_bondAverage_eq_zero (S := (S : Set V))
    (q := crossingBonds Γ S (R ∪ M)) hX.bonds hX.sites (dependsOn_regionGlobalWeight A R)
    (fun ζ => (regionGlobalWeight_dependsOn_sites A R ζ).mono fun v hv => dRS v hv)
    (dependsOn_regionGlobalWeight A S) (regionGlobalWeight_dependsOn_sites A S) hYb
    (fun ζ => (hYs ζ).mono (Set.compl_subset_compl.mpr
      (Finset.coe_subset.mpr Finset.subset_union_left)))
    (fun e he => ⟨((loc e).1 he).1, fun h₁ h₂ => Set.notMem_compl_iff.mpr (((loc e).1 he).2 h₁ h₂)⟩)
    (fun e he => (loc e).2.1 he)
    (fun e he => ⟨((loc e).2.2.1 he).1, fun h₁ h₂ =>
      Set.notMem_compl_iff.mpr (((loc e).2.2.1 he).2.1 h₁ h₂),
      ((loc e).2.2.1 he).2.2⟩)
    (fun e he => (loc e).2.2.2 he) h
  set c := crossingBonds Γ R S
  set q := crossingBonds Γ S (R ∪ M)
  set J := (regionBoundaryBonds Γ M)ᶜ with hJ
  let D : VirtualConfig A → (V → Fin d) → ℂ := fun ζ σ =>
    X ζ σ - ∑ ω, regionGlobalWeight A S (q.piecewise ζ ω) σ * Z ω ζ σ
  -- the part of `X` outside the range of the weight of `S` vanishes
  have hDR : ∀ σ, bondAverage (J \ c) (fun ζ => D ζ σ * regionGlobalWeight A R ζ σ) = 0 := by
    intro σ
    funext η
    refine Eq.trans ?_ (congrFun (hD η η σ) η)
    refine congrArg _ (Finset.sum_congr rfl fun ω _ =>
      congrArg (fun κ => D κ σ * regionGlobalWeight A R κ σ) (funext fun e => ?_))
    by_cases h₁ : e ∈ c <;> by_cases h₂ : e ∈ J <;> simp [Set.piecewise, h₁, h₂]
  have hDb : ∀ σ, DependsOn (fun ζ => D ζ σ) (regionBoundaryBonds Γ (R ∪ M)) := by
    intro σ ζ ξ h'
    refine congrArg₂ (· - ·) (hX.bonds σ h') (Finset.sum_congr rfl fun ω _ => congrArg₂ _ ?_
      (hZb ω σ fun e he => h' e he.1))
    refine congrArg (regionGlobalWeight A S · σ) (funext fun e => ?_)
    by_cases he : e ∈ q
    · simpa [he] using h' e (hqP he)
    · simp [he]
  have hDs : ∀ ζ, DependsOn (D ζ) ((R ∪ M : Finset V) : Set V)ᶜ := by
    intro ζ σ τ h'
    refine congrArg₂ (· - ·) (hX.sites ζ h') (Finset.sum_congr rfl fun ω _ => congrArg₂ _
      (regionGlobalWeight_dependsOn_sites A S _ fun v hv => h' v ?_)
      (hZs ω ζ fun v hv => h' v hv.1))
    intro hv'
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hv') with h | h
    exacts [dRS v h hv, Finset.disjoint_left.mp hSM hv h]
  have hD0 : ∀ ζ σ, D ζ σ = 0 := by
    refine hinj.eq_zero_of_bondAverage hpos (s := J \ c) hDb hDs fun σ => ?_
    have hcr : DependsOn (fun ζ => D ζ σ) (crossingBonds Γ R M)ᶜ := (hDb σ).mono fun e he he' => by
      simp only [regionBoundaryBonds, ManyBody.IsRegionBoundaryEdge, crossingBonds,
        Set.mem_ofPred_eq, Finset.mem_union] at he he'
      tauto
    have hwM : DependsOn (fun ζ => regionGlobalWeight A M ζ σ) (J \ c)ᶜ :=
      (dependsOn_regionGlobalWeight A M σ).mono fun e he he' => he'.1 he
    have h₁ : (fun ζ => D ζ σ * regionGlobalWeight A (R ∪ M) ζ σ) =
        bondAverage (crossingBonds Γ R M) fun ζ => D ζ σ *
          (regionGlobalWeight A R ζ σ * regionGlobalWeight A M ζ σ) := by
      rw [bondAverage_mul hcr, bondAverage_crossingBonds A hRM]
    have h₂ : (fun ζ => D ζ σ * (regionGlobalWeight A R ζ σ * regionGlobalWeight A M ζ σ)) =
        fun ζ => regionGlobalWeight A M ζ σ * (D ζ σ * regionGlobalWeight A R ζ σ) := by
      funext ζ; ring
    rw [h₁, bondAverage_bondAverage, Set.union_comm, ← bondAverage_bondAverage, h₂,
      bondAverage_mul hwM, hDR]
    funext ζ
    simp [bondAverage]
  -- contract the resulting expression along the bonds between `S` and the rest
  refine satisfiesRegionCondition_of_sum hpos
    (H := fun i : VirtualConfig A × VirtualConfig A => Z i.1 i.2)
    (fun i => (regionBoundaryBonds Γ (R ∪ M))ᶜ.piecewise i.1 i.2)
    (fun i => (hZs i.1 i.2).mono fun v hv hv' => ?_) fun σ => ?_
  · rcases Finset.mem_union.mp (Finset.mem_coe.mp hv') with h | h
    exacts [hv.2 h, hv.1 h]
  · rw [hX.sum_eq, Fintype.sum_prod_type, ]
    have hXZ : ∀ ζ, X ζ σ = ∑ ω, regionGlobalWeight A S (q.piecewise ζ ω) σ * Z ω ζ σ :=
      fun ζ => sub_eq_zero.mp (hD0 ζ σ)
    simp only [hXZ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have h₁ := ((averageEq_regionGlobalWeight_union A
      (Finset.disjoint_union_right.mpr ⟨hRS.symm, hSM⟩) σ).prescribe
        (Set.disjoint_compl_left_iff_subset.mpr hqP) ω).mul_left
        (h := fun ζ => Z ω ζ σ) ((hZb ω σ).mono Set.inter_subset_right)
    refine Eq.trans ?_ (h₁.sum_eq.symm.trans (Finset.sum_congr rfl fun ζ _ => by congr!))
    refine Finset.sum_congr rfl fun ζ _ => ?_
    rw [mul_comm (regionGlobalWeight A S _ σ), mul_assoc]
    refine congrArg _ (congrArg₂ _ (dependsOn_regionGlobalWeight A S σ fun e he => ?_)
      (dependsOn_regionGlobalWeight A _ σ fun e he => ?_))
    · by_cases h₂ : e ∈ q
      · simp [Set.piecewise, h₂, hqP h₂]
      · have : e ∉ regionBoundaryBonds Γ (R ∪ M) := by
          have h₃ := dRS e.val.1; have h₄ := dRS e.val.2
          have dSM := fun v (h : v ∈ S) => Finset.disjoint_left.mp hSM h
          have h₅ := dSM e.val.1; have h₆ := dSM e.val.2
          simp only [q, regionBoundaryBonds, ManyBody.IsRegionBoundaryEdge, crossingBonds,
            Set.mem_ofPred_eq, Finset.mem_union] at he h₂ h₃ h₄ ⊢
          grind
        simp [Set.piecewise, h₂, this]
    · simp [Set.piecewise, show e ∈ regionBoundaryBonds Γ (R ∪ M) from he]

/-- **Intersection of two regional conditions.** Let \(R\) be injective and let \(R\cap S\) be
injective. If no bond joins \(R\setminus S\) to \(S\setminus R\), the regional conditions of \(R\)
and of \(S\) imply the condition of \(R\cup S\). -/
theorem SatisfiesRegionCondition.union {A : Tensor Γ d} {R S : Finset V}
    {ψ : (V → Fin d) → ℂ} (hR : SatisfiesRegionCondition A R ψ)
    (hS : SatisfiesRegionCondition A S ψ) (hinj : RegionBlockedTensorInjective A R)
    (hRS : RegionBlockedTensorInjective A (R ∩ S)) (hpos : ∀ e, 0 < A.bondDim e)
    (hadj : ∀ u ∈ R \ S, ∀ v ∈ S \ R, ¬ Γ.Adj u v) :
    SatisfiesRegionCondition A (R ∪ S) ψ := by
  classical
  have eR : R \ S ∪ R ∩ S = R := Finset.sdiff_union_inter R S
  have eS : S \ R ∪ R ∩ S = S := by rw [Finset.inter_comm, Finset.sdiff_union_inter]
  have dR : Disjoint (R \ S) (R ∩ S) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have dS : Disjoint (S \ R) (R ∩ S) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have dRS : Disjoint (R \ S) (S \ R) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_sdiff]; tauto
  have hc : crossingBonds Γ (R \ S) (S \ R) = ∅ := Set.eq_empty_of_forall_notMem fun e he => by
    rcases he with h | h
    exacts [hadj _ h.1 _ h.2 e.property.2, hadj _ h.2 _ h.1 e.property.2.symm]
  obtain ⟨X, hX⟩ := hR.exists_isBoundaryCoefficient hpos
  obtain ⟨Y, hY⟩ := hS.exists_isBoundaryCoefficient hpos
  rw [← eR] at hX
  rw [← eS] at hY
  have h := hX.satisfiesRegionCondition_union hY.bonds hY.sites dR dS dRS (by rwa [eR]) hpos
    fun ζ₀ ξ σ => by
      have hp : ∀ κ ζ : VirtualConfig A, (crossingBonds Γ (R \ S) (S \ R)).piecewise κ ζ = ζ :=
        fun κ ζ => funext fun e => Set.piecewise_eq_of_notMem _ _ _ (hc ▸ Set.notMem_empty e)
      simp only [hp]
      have hcomm : (fun ζ => regionGlobalWeight A (S \ R) ζ σ * Y ζ σ) =
          fun ζ => Y ζ σ * regionGlobalWeight A (S \ R) ζ σ := funext fun _ => mul_comm _ _
      rw [hcomm]
      exact (hX.averageEq hY hRS hpos dR dS σ).mono fun e he => he.2
  rwa [eR, Finset.sdiff_union_self_eq_union, Finset.union_comm] at h

end TNLean.PEPS
