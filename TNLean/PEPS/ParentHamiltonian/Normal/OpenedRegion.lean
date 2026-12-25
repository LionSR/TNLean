/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Normal.RegionGluing
import Mathlib.Tactic.Ring

/-!
# Regions cut open along a set of bonds

If a rectangle on a torus is as long as the period, the parent interaction of the source is defined
on the block of tensors with open ends: the bonds that wind around the torus are not contracted, and
both of their ends are boundary labels. For a region \(R\), a set \(q\) of its internal bonds, and a
part \(F\) of \(R\), `openedRegionWeight` contracts the internal bonds outside \(q\) and gives the
ends of the bonds of \(q\) at \(F\) and at \(R\setminus F\) separate labels. The span of these
tensors is `openedRegionGroundSpace`. It contains the ground space with \(q\) contracted
(`SatisfiesRegionCondition.opened`), and it equals that space when \(q\) is empty.

Source: CPGSV21, arXiv:2011.12127, Section IV.C.1, lines 2003--2011, and Section IV.C, lines
2048--2095. The convention is recorded in `docs/paper-gaps/cpgsv21_normal_range_reduction.tex`.
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators ComplexOrder Matrix

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}

open scoped Classical in
/-- The contraction of the region `R` cut open along the bonds `q`. The labels `ζ` are used for the
bonds leaving `R` and for the ends of the bonds of `q` outside `F`; the labels `ξ` are used for the
ends of the bonds of `q` in `F`. -/
noncomputable def openedRegionWeight (A : Tensor Γ d) (R F : Finset V) (q : Set (Edge Γ))
    (ζ ξ : VirtualConfig A) (σ : RegionPhysicalConfig (d := d) R) : ℂ :=
  bondAverage (regionInternalBonds Γ R \ q) (fun ω => ∏ v : {v // v ∈ R},
    A.component v.val (fun ie => if v.val ∈ F then q.piecewise ξ ω ie.val else ω ie.val) (σ v)) ζ

/-- The ground space of the region `R` cut open along `q`: the span of the opened contractions over
all boundary labels. Source: CPGSV21, arXiv:2011.12127, lines 2003--2011. -/
noncomputable def openedRegionGroundSpace (A : Tensor Γ d) (R F : Finset V) (q : Set (Edge Γ)) :
    Submodule ℂ (RegionPhysicalConfig (d := d) R → ℂ) :=
  Submodule.span ℂ (Set.range fun p : VirtualConfig A × VirtualConfig A =>
    openedRegionWeight A R F q p.1 p.2)

/-- All slices of a vector over `R` lie in the ground space of `R` cut open along `q`. -/
def SatisfiesOpenedRegionCondition (A : Tensor Γ d) (R F : Finset V) (q : Set (Edge Γ))
    (ψ : (V → Fin d) → ℂ) : Prop :=
  ∀ τ, regionSliceMap R τ ψ ∈ openedRegionGroundSpace A R F q

open scoped Classical in
/-- The opened contraction of `R` is the contraction of the weights of two complementary parts `D`
and `R \ D` along the bonds joining them that do not belong to `q`. -/
theorem openedRegionWeight_eq (A : Tensor Γ d) {R F D : Finset V} {q : Set (Edge Γ)}
    (hFD : F ⊆ D) (hDR : D ⊆ R) (hq : q ⊆ crossingBonds Γ D (R \ D))
    (hDF : ∀ v ∈ D, v ∉ F → ∀ e ∈ q, e.val.1 ≠ v ∧ e.val.2 ≠ v)
    (ζ ξ : VirtualConfig A) (σ : V → Fin d) :
    openedRegionWeight A R F q ζ ξ (fun v => σ v.val) =
      bondAverage (crossingBonds Γ D (R \ D) \ q) (fun ω =>
        regionGlobalWeight A D (q.piecewise ξ ω) σ * regionGlobalWeight A (R \ D) ω σ) ζ := by
  have hd : ∀ v ∈ D, v ∉ R \ D := fun v h h' => (Finset.mem_sdiff.mp h').2 h
  -- the product over the region
  have h0 : (fun ω : VirtualConfig A => ∏ v : {v // v ∈ R}, A.component v.val
      (fun ie => if v.val ∈ F then q.piecewise ξ ω ie.val else ω ie.val) (σ v.val)) =
      fun ω => regionVertexWeight A D (q.piecewise ξ ω) σ * regionVertexWeight A (R \ D) ω σ := by
    funext ω
    rw [Finset.prod_coe_sort R fun v => A.component v
      (fun ie => if v ∈ F then q.piecewise ξ ω ie.val else ω ie.val) (σ v),
      ← Finset.prod_sdiff hDR, mul_comm]
    refine congrArg₂ _ (Finset.prod_congr rfl fun v hv => ?_) (Finset.prod_congr rfl fun v hv => ?_)
    · refine congrArg (A.component v · (σ v)) (funext fun ie => ?_)
      by_cases hF : v ∈ F
      · simp [hF]
      · have : ie.val ∉ q := fun h => by
          have h' := hDF v hv hF _ h
          rcases ie.property with h'' | h''
          exacts [h'.1 h'', h'.2 h'']
        simp [hF, this]
    · have hF : v ∉ F := fun h => (Finset.mem_sdiff.mp hv).2 (hFD h)
      simp [hF]
  have hqD : Disjoint q (regionInternalBonds Γ D) := Set.disjoint_left.mpr fun e he he' => by
    rcases hq he with h | h
    exacts [hd _ he'.2 h.2, hd _ he'.1 h.1]
  -- the weight of the two parts
  have h1 : (fun ω : VirtualConfig A => regionGlobalWeight A D (q.piecewise ξ ω) σ *
      regionGlobalWeight A (R \ D) ω σ) =
      bondAverage (regionInternalBonds Γ D ∪ regionInternalBonds Γ (R \ D)) fun ω =>
        regionVertexWeight A D (q.piecewise ξ ω) σ * regionVertexWeight A (R \ D) ω σ := by
    have hD : (fun ω => regionGlobalWeight A D (q.piecewise ξ ω) σ) =
        bondAverage (regionInternalBonds Γ D) fun ω => regionVertexWeight A D (q.piecewise ξ ω) σ :=
      (bondAverage_prescribe hqD (fun ω => regionVertexWeight A D ω σ) ξ).symm
    have hDdep := dependsOn_prescribe (t := q) (dependsOn_regionVertexWeight A D σ) ξ
    have hDdep' := dependsOn_prescribe (t := q) (dependsOn_regionGlobalWeight A D σ) ξ
    have e1 := bondAverage_mul (s := regionInternalBonds Γ (R \ D)) (hDdep.mono (by
      rintro e ⟨he, -⟩ ⟨h₁, h₂⟩
      rcases he with ⟨h, _⟩ | h | h
      exacts [hd _ h h₁, hd _ h.1 h₁, hd _ h.2 h₂])) fun ω => regionVertexWeight A (R \ D) ω σ
    have e2 := bondAverage_mul (s := regionInternalBonds Γ D)
      ((dependsOn_regionGlobalWeight A (R \ D) σ).mono (by
        rintro e he ⟨h₁, h₂⟩
        rcases he with h | h
        exacts [hd _ h₁ h.1, hd _ h₂ h.2])) fun ω => regionVertexWeight A D (q.piecewise ξ ω) σ
    rw [← bondAverage_bondAverage, e1]
    refine Eq.trans ?_ ((congrArg _ (funext fun ω => mul_comm _ _)).trans e2).symm
    funext ω
    rw [mul_comm]
    exact congrArg _ (congrFun hD ω)
  have h2 : crossingBonds Γ D (R \ D) \ q ∪
      (regionInternalBonds Γ D ∪ regionInternalBonds Γ (R \ D)) = regionInternalBonds Γ R \ q := by
    ext e
    have h₁ := @hDR e.val.1
    have h₂ := @hDR e.val.2
    have h₃ : e ∈ q → e ∉ regionInternalBonds Γ D := fun h => Set.disjoint_left.mp hqD h
    have h₄ := @hq e
    simp only [crossingBonds, regionInternalBonds, Set.mem_union, Set.mem_sdiff,
      Set.mem_ofPred_eq, Finset.mem_sdiff] at h₁ h₂ h₃ h₄ ⊢
    grind
  unfold openedRegionWeight
  rw [h0, h1, bondAverage_bondAverage, h2]

/-- `X` is a boundary coefficient of `ψ` on the region `R` cut open along `q`: contracting it with
the opened weight gives `ψ`. -/
structure IsOpenedCoefficient (A : Tensor Γ d) (R F : Finset V) (q : Set (Edge Γ))
    (ψ : (V → Fin d) → ℂ) (X : VirtualConfig A → VirtualConfig A → (V → Fin d) → ℂ) : Prop where
  /-- The first argument matters only on the bonds leaving `R` and on `q`. -/
  bonds : ∀ ξ σ, DependsOn (fun ζ => X ζ ξ σ) (regionBoundaryBonds Γ R ∪ q)
  /-- The second argument matters only on `q`. -/
  seam : ∀ ζ σ, DependsOn (fun ξ => X ζ ξ σ) q
  /-- The coefficient depends only on the sites outside `R`. -/
  sites : ∀ ζ ξ, DependsOn (X ζ ξ) (R : Set V)ᶜ
  /-- The contraction with the opened weight is `ψ`. -/
  sum_eq : ∀ σ, ψ σ = ∑ ζ, ∑ ξ, X ζ ξ σ * openedRegionWeight A R F q ζ ξ fun v => σ v.val

/-- Dependence of the opened weight on its first labels. -/
theorem dependsOn_openedRegionWeight (A : Tensor Γ d) (R F : Finset V) (q : Set (Edge Γ))
    (ξ : VirtualConfig A) (σ : RegionPhysicalConfig (d := d) R) :
    DependsOn (fun ζ => openedRegionWeight A R F q ζ ξ σ) (regionBoundaryBonds Γ R ∪ q) := by
  classical
  refine (dependsOn_bondAverage (t := regionInternalBonds Γ R ∪ regionBoundaryBonds Γ R)
    fun ω ω' h => Finset.prod_congr rfl fun v _ =>
      congrArg (A.component v.val · (σ v)) (funext fun ie => ?_)).mono ?_
  · have he : ω ie.val = ω' ie.val := by
      refine h _ ?_
      have hv := v.property
      simp only [regionInternalBonds, regionBoundaryBonds, ManyBody.IsRegionBoundaryEdge,
        Set.mem_union, Set.mem_ofPred_eq]
      rcases ie.property with h | h <;> rw [h] <;> tauto
    by_cases hq : ie.val ∈ q <;> simp [hq, he]
  · rintro e ⟨h | h, h'⟩
    · exact Or.inr (by_contra fun hq => h' ⟨h, hq⟩)
    · exact Or.inl h

/-- Dependence of the opened weight on its second labels. -/
theorem dependsOn_openedRegionWeight_seam (A : Tensor Γ d) (R F : Finset V) (q : Set (Edge Γ))
    (ζ : VirtualConfig A) (σ : RegionPhysicalConfig (d := d) R) :
    DependsOn (fun ξ => openedRegionWeight A R F q ζ ξ σ) q := by
  classical
  intro ξ ξ' h
  refine congrArg _ (Finset.sum_congr rfl fun ω _ => Finset.prod_congr rfl fun v _ =>
    congrArg (A.component v.val · (σ v)) (funext fun ie => ?_))
  by_cases hq : ie.val ∈ q
  · simp [hq, h _ hq]
  · simp [hq]

/-- Every vector satisfying an opened condition has a boundary coefficient. -/
theorem SatisfiesOpenedRegionCondition.exists_isOpenedCoefficient {A : Tensor Γ d}
    {R F : Finset V} {q : Set (Edge Γ)} {ψ : (V → Fin d) → ℂ}
    (hψ : SatisfiesOpenedRegionCondition A R F q ψ) : ∃ X, IsOpenedCoefficient A R F q ψ X := by
  classical
  choose y hy using fun τ => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hψ τ)
  let r : (V → Fin d) → RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ R) :=
    fun σ w => σ w.val
  have hr : ∀ {σ τ : V → Fin d}, (∀ v ∈ (R : Set V)ᶜ, σ v = τ v) → r σ = r τ := fun h =>
    funext fun w => h _ (Finset.mem_sdiff.mp w.property).2
  have hcompl : ∀ (s : Set (Edge Γ)) (k : VirtualConfig A → ℂ), DependsOn (bondAverage sᶜ k) s :=
    fun s k => by
      have := dependsOn_bondAverage (s := sᶜ) (dependsOn_univ k)
      rwa [← Set.compl_eq_univ_sdiff, compl_compl] at this
  refine ⟨fun ζ ξ σ => bondAverage qᶜ (fun ξ => bondAverage (regionBoundaryBonds Γ R ∪ q)ᶜ
    (fun ζ => y (r σ) (ζ, ξ)) ζ) ξ, fun ξ σ ζ ζ' h => ?_, fun ζ σ => hcompl _ _,
    fun ζ ξ σ τ h => by simp only [hr h], fun σ => ?_⟩
  · exact congrArg (fun f => bondAverage qᶜ f ξ)
      (funext fun ω => hcompl _ (fun ζ => y (r σ) (ζ, ω)) h)
  · have hσ : assembleRegionσ R (fun w => σ w.val) (r σ) = σ := by
      funext v; simp [assembleRegionσ, r]
    have hsum : ∀ {s : Set (Edge Γ)} {k w : VirtualConfig A → ℂ}, DependsOn w s →
        ∑ ζ, bondAverage sᶜ k ζ * w ζ = ∑ ζ, k ζ * w ζ := fun {s k w} hw => by
      rw [← sum_bondAverage sᶜ fun ζ => k ζ * w ζ]
      simp only [mul_comm (k _)]
      rw [bondAverage_mul (hw.mono (compl_compl _).ge)]
      simp only [mul_comm]
    simp only [hsum (dependsOn_openedRegionWeight_seam A R F q _ _)]
    rw [Finset.sum_comm]
    simp only [hsum (dependsOn_openedRegionWeight A R F q _ _)]
    rw [Finset.sum_comm, show ψ σ = regionSliceMap R (r σ) ψ fun w => σ w.val from
      (congrArg ψ hσ).symm, ← hy (r σ), Finset.sum_apply, Fintype.sum_prod_type]
    rfl

open scoped Classical in
/-- The contraction of an opened boundary coefficient, in terms of the weights of two parts. -/
theorem IsOpenedCoefficient.sum_eq_of_split {A : Tensor Γ d} {R F D : Finset V}
    {q : Set (Edge Γ)} {ψ : (V → Fin d) → ℂ}
    {X : VirtualConfig A → VirtualConfig A → (V → Fin d) → ℂ}
    (hX : IsOpenedCoefficient A R F q ψ X)
    (hFD : F ⊆ D) (hDR : D ⊆ R) (hq : q ⊆ crossingBonds Γ D (R \ D))
    (hDF : ∀ v ∈ D, v ∉ F → ∀ e ∈ q, e.val.1 ≠ v ∧ e.val.2 ≠ v) (σ : V → Fin d) :
    ψ σ = ∑ ζ, ∑ ξ, X ζ ξ σ * (regionGlobalWeight A D (q.piecewise ξ ζ) σ *
      regionGlobalWeight A (R \ D) ζ σ) := by
  rw [hX.sum_eq, Finset.sum_comm, Finset.sum_comm (f := fun ζ ξ => X ζ ξ σ * (_ * _))]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  simp only [openedRegionWeight_eq A hFD hDR hq hDF]
  refine ((congrArg (fun f => ∑ ζ, f ζ) (bondAverage_mul ((hX.bonds ξ σ).mono ?_) _)).symm.trans
    (sum_bondAverage _ _))
  rintro e he ⟨he', heq⟩
  rcases he with he | he
  · have h₁ := @hDR e.val.1
    have h₂ := @hDR e.val.2
    simp only [regionBoundaryBonds, ManyBody.IsRegionBoundaryEdge, crossingBonds,
      Set.mem_ofPred_eq, Finset.mem_sdiff] at he he'
    tauto
  · exact heq he

/-- The condition with contracted bonds implies the condition with the bonds cut open. -/
theorem SatisfiesRegionCondition.opened {A : Tensor Γ d} {R : Finset V} {ψ : (V → Fin d) → ℂ}
    (hψ : SatisfiesRegionCondition A R ψ) (hpos : ∀ e, 0 < A.bondDim e) (F : Finset V)
    {q : Set (Edge Γ)} (hq : q ⊆ regionInternalBonds Γ R) :
    SatisfiesOpenedRegionCondition A R F q ψ := by
  classical
  obtain ⟨X, hX⟩ := hψ.exists_isBoundaryCoefficient hpos
  intro τ
  have hw : ∀ ζ (σ : V → Fin d), regionGlobalWeight A R ζ σ =
      (Fintype.card (VirtualConfig A) : ℂ)⁻¹ * ∑ ω, openedRegionWeight A R F q
        (q.piecewise ω ζ) (q.piecewise ω ζ) fun v => σ v.val := by
    intro ζ σ
    have key : ∀ κ : VirtualConfig A, bondAverage (regionInternalBonds Γ R \ q)
        (fun ξ => regionVertexWeight A R ξ σ) κ =
          openedRegionWeight A R F q κ κ fun v => σ v.val := fun κ => by
      refine congrArg _ (Finset.sum_congr rfl fun ω _ => ?_)
      refine (Finset.prod_coe_sort R _).symm.trans ?_
      refine Finset.prod_congr rfl fun v _ =>
        congrArg (A.component v.val · (σ v.val)) (funext fun ie => ?_)
      by_cases hF : v.val ∈ F <;> by_cases he : ie.val ∈ q <;> simp [hF, he]
    simp only [← key]
    have h := congrFun (bondAverage_bondAverage q (regionInternalBonds Γ R \ q)
      fun ξ => regionVertexWeight A R ξ σ) ζ
    rw [Set.union_sdiff_cancel hq] at h
    refine h.symm.trans ?_
    unfold bondAverage
    congr! 4
  by_cases hd : Nonempty (V → Fin d)
  · obtain ⟨σ₀⟩ := hd
    let ρ : V → Fin d := assembleRegionσ R (fun w => σ₀ w.val) τ
    have : regionSliceMap R τ ψ = ∑ ζ, ∑ ω, (X ζ ρ * (Fintype.card (VirtualConfig A) : ℂ)⁻¹) •
        openedRegionWeight A R F q (q.piecewise ω ζ) (q.piecewise ω ζ) := by
      funext σ
      rw [Finset.sum_apply]
      refine (hX.sum_eq (assembleRegionσ R σ τ)).trans (Finset.sum_congr rfl fun ζ _ => ?_)
      rw [hw, Finset.sum_apply, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      refine congrArg₂ _ (congrArg (· * _) (hX.sites ζ fun v hv => ?_))
        (congrArg _ (funext fun w => ?_))
      · simp [ρ, assembleRegionσ, show v ∉ R from hv]
      · exact assembleRegionσ_mem R σ τ w
    rw [this]
    exact Submodule.sum_mem _ fun ζ _ => Submodule.sum_mem _ fun ω _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(_, _), rfl⟩)
  · have : regionSliceMap R τ ψ = 0 := funext fun σ => (hd ⟨assembleRegionσ R σ τ⟩).elim
    rw [this]
    exact zero_mem _

/-- Without cut bonds the opened condition is the regional condition. -/
theorem SatisfiesOpenedRegionCondition.of_seam_eq_empty {A : Tensor Γ d} {R F : Finset V}
    {ψ : (V → Fin d) → ℂ} (hψ : SatisfiesOpenedRegionCondition A R F ∅ ψ)
    (hpos : ∀ e, 0 < A.bondDim e) (hF : F ⊆ R) : SatisfiesRegionCondition A R ψ := by
  classical
  obtain ⟨X, hX⟩ := hψ.exists_isOpenedCoefficient
  refine satisfiesRegionCondition_of_sum hpos (ι := VirtualConfig A × VirtualConfig A)
    (H := fun i => X i.1 i.2) (fun i => i.1) (fun i => hX.sites _ _) fun σ => ?_
  rw [Fintype.sum_prod_type, hX.sum_eq_of_split hF subset_rfl (Set.empty_subset _)
    (fun _ _ _ e he => he.elim) σ]
  refine Finset.sum_congr rfl fun ζ _ => Finset.sum_congr rfl fun ξ _ => congrArg _ ?_
  have h : regionGlobalWeight A (R \ R) ζ σ = 1 := by
    rw [sdiff_self]
    exact congrFun (bondAverage_eq_self (f := fun ξ : VirtualConfig A =>
      regionVertexWeight A ∅ ξ σ) fun _ _ _ => rfl) ζ
  rw [h, mul_one]
  exact congrArg (regionGlobalWeight A R · σ) (funext fun e => ite_eq_right (Set.notMem_empty e))

/-- The kernel of a sum of positive interactions consists of the vectors whose slices lie in the
kernels of the interactions. -/
theorem mem_ker_hamiltonian_ofPlace_iff {ι : Type*} [Fintype ι] (R : ι → Finset V)
    {h : (i : ι) → Matrix (RegionPhysicalConfig (d := d) (R i))
      (RegionPhysicalConfig (d := d) (R i)) ℂ} (hh : ∀ i, (h i).PosSemidef)
    (ψ : (V → Fin d) → ℂ) :
    ψ ∈ (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d) R h).hamiltonian).ker ↔
      ∀ i τ, regionSliceMap (R i) τ ψ ∈ (Matrix.mulVecLin (h i)).ker := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
    ManyBody.Interaction.hamiltonian_mulVec_eq_zero_iff
      (Φ := ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d) R h)
      fun i ↦ ManyBody.posSemidef_place (X := fun _ ↦ Fin _) (hh i)]
  refine forall_congr' fun i => ?_
  rw [ManyBody.Interaction.ofPlace_term]
  constructor
  · intro hzero τ
    refine LinearMap.mem_ker.mpr (funext fun σ => ?_)
    exact (place_mulVec_assemble (R i) (h i) ψ σ τ).symm.trans (congrFun hzero _)
  · intro hslice
    funext η
    obtain ⟨⟨σ, τ⟩, rfl⟩ := (regionConfigEquiv (d := d) (R i)).symm.surjective η
    exact (place_mulVec_assemble (R i) (h i) ψ σ τ).trans
      (congrFun (LinearMap.mem_ker.mp (hslice τ)) σ)

end TNLean.PEPS
