/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Injective.InjectiveRegionSupport
public import TNLean.PEPS.ParentHamiltonian.Normal.BondAverage

/-!
# Region weights as functions of global configurations

The contraction of a PEPS over a region \(R\) is written as a function
\(w_R(\zeta,\sigma)\) of a labelling \(\zeta\) of all bonds and a configuration \(\sigma\) of
all sites. It depends only on the labels of the bonds leaving \(R\) and on the sites of \(R\), and
it is a nonzero multiple of the open region tensor. The weights of two disjoint regions multiply,
after averaging over the bonds that join them, to the weight of the union.

Source: CPGSV21, arXiv:2011.12127, regional contractions of Section IV.C.1, lines 2003--2011.
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}

/-! ### Bonds of a region -/

/-- The bonds with both ends in a region. -/
def regionInternalBonds (Γ : SimpleGraph V) (R : Finset V) : Set (Edge Γ) :=
  {e | e.val.1 ∈ R ∧ e.val.2 ∈ R}

/-- The bonds with exactly one end in a region. -/
def regionBoundaryBonds (Γ : SimpleGraph V) (R : Finset V) : Set (Edge Γ) :=
  {e | ManyBody.IsRegionBoundaryEdge R e}

/-- The bonds joining two regions. -/
def crossingBonds (Γ : SimpleGraph V) (R S : Finset V) : Set (Edge Γ) :=
  {e | (e.val.1 ∈ R ∧ e.val.2 ∈ S) ∨ (e.val.1 ∈ S ∧ e.val.2 ∈ R)}

/-! ### Region weights as functions of global configurations -/

/-- The product of the tensors of a region. -/
noncomputable def regionVertexWeight (A : Tensor Γ d) (R : Finset V) (ζ : VirtualConfig A)
    (σ : V → Fin d) : ℂ :=
  ∏ v ∈ R, A.component v (fun ie => ζ ie.val) (σ v)

/-- The contraction of a region, as a function of global configurations. -/
noncomputable def regionGlobalWeight (A : Tensor Γ d) (R : Finset V) (ζ : VirtualConfig A)
    (σ : V → Fin d) : ℂ :=
  bondAverage (regionInternalBonds Γ R) (fun ξ => regionVertexWeight A R ξ σ) ζ

omit [Fintype V] in
/-- The product of the tensors of a region depends only on the labels of the bonds that touch it. -/
theorem dependsOn_regionVertexWeight (A : Tensor Γ d) (R : Finset V) (σ : V → Fin d) :
    DependsOn (fun ζ => regionVertexWeight A R ζ σ)
      (regionInternalBonds Γ R ∪ regionBoundaryBonds Γ R) := by
  intro ζ ξ h
  refine Finset.prod_congr rfl fun v hv => congrArg (A.component v · (σ v)) (funext fun e => ?_)
  refine h e.val ?_
  simp only [regionInternalBonds, regionBoundaryBonds, ManyBody.IsRegionBoundaryEdge,
    Set.mem_union, Set.mem_ofPred_eq]
  rcases e.property with h | h <;> rw [h] <;> tauto

/-- The region weight depends only on the labels of the bonds leaving the region. -/
theorem dependsOn_regionGlobalWeight (A : Tensor Γ d) (R : Finset V) (σ : V → Fin d) :
    DependsOn (fun ζ => regionGlobalWeight A R ζ σ) (regionBoundaryBonds Γ R) := by
  refine (dependsOn_bondAverage (dependsOn_regionVertexWeight A R σ)).mono ?_
  rintro e ⟨h | h, h'⟩
  exacts [absurd h h', h]

/-- The region weight depends only on the sites of the region. -/
theorem regionGlobalWeight_dependsOn_sites (A : Tensor Γ d) (R : Finset V)
    (ζ : VirtualConfig A) : DependsOn (regionGlobalWeight A R ζ) (R : Set V) := by
  intro σ τ h
  unfold regionGlobalWeight bondAverage
  refine congrArg _ (Finset.sum_congr rfl fun ω _ => Finset.prod_congr rfl fun v hv => ?_)
  rw [h v hv]

/-- **Contraction of two disjoint regions.** Averaging the product of two region weights over the
bonds joining the regions gives the weight of their union. -/
theorem bondAverage_crossingBonds (A : Tensor Γ d) {R S : Finset V} (hRS : Disjoint R S)
    (σ : V → Fin d) :
    bondAverage (crossingBonds Γ R S)
        (fun ξ => regionGlobalWeight A R ξ σ * regionGlobalWeight A S ξ σ) =
      fun ζ => regionGlobalWeight A (R ∪ S) ζ σ := by
  have hd := fun v (h : v ∈ R) => Finset.disjoint_left.mp hRS h
  have h1 : (bondAverage (regionInternalBonds Γ S) fun ξ => regionVertexWeight A (R ∪ S) ξ σ) =
      fun ξ => regionGlobalWeight A S ξ σ * regionVertexWeight A R ξ σ := by
    simp only [regionVertexWeight, Finset.prod_union hRS]
    refine (bondAverage_mul (f := fun ξ => regionVertexWeight A R ξ σ)
      ((dependsOn_regionVertexWeight A R σ).mono ?_) _).trans (funext fun ξ => mul_comm _ _)
    rintro e he ⟨h₁, h₂⟩
    rcases he with ⟨h, _⟩ | h | h
    exacts [hd _ h h₁, hd _ h.1 h₁, hd _ h.2 h₂]
  have h2 : (fun ξ => regionGlobalWeight A R ξ σ * regionGlobalWeight A S ξ σ) =
      bondAverage (regionInternalBonds Γ R ∪ regionInternalBonds Γ S)
        fun ξ => regionVertexWeight A (R ∪ S) ξ σ := by
    rw [← bondAverage_bondAverage, h1, bondAverage_mul (f := fun ξ => regionGlobalWeight A S ξ σ)
      ((dependsOn_regionGlobalWeight A S σ).mono ?_)]
    · exact funext fun ξ => mul_comm _ _
    · rintro e he ⟨h₁, h₂⟩
      rcases he with h | h
      exacts [hd _ h₁ h.1, hd _ h₂ h.2]
  have h3 : crossingBonds Γ R S ∪ (regionInternalBonds Γ R ∪ regionInternalBonds Γ S) =
      regionInternalBonds Γ (R ∪ S) := by
    ext e
    simp only [crossingBonds, regionInternalBonds, Set.mem_union, Set.mem_ofPred_eq,
      Finset.mem_union]
    tauto
  rw [h2, bondAverage_bondAverage, h3]
  rfl

/-! ### Comparison with the open region tensor -/

/-- The global weight is a nonzero multiple of the open region tensor; the multiple depends only
on the boundary labels. -/
theorem exists_regionGlobalWeight_eq (A : Tensor Γ d) (R : Finset V)
    (hpos : ∀ e, 0 < A.bondDim e) :
    ∃ c : RegionBoundaryConfig A R → ℂ, (∀ μ, c μ ≠ 0) ∧ ∀ ζ σ,
      regionGlobalWeight A R ζ σ = c (regionBoundaryLabel A R ζ) *
        openRegionWeight A R (regionBoundaryLabel A R ζ) (fun w => σ w.val) := by
  classical
  let N : RegionBoundaryConfig A R → ℕ := fun μ =>
    (Finset.univ.filter fun ω : VirtualConfig A => regionBoundaryLabel A R ω = μ).card
  have hN : ∀ μ, N μ ≠ 0 := fun μ => by
    refine Finset.card_ne_zero.mpr
      ⟨fun e => if h : ManyBody.IsRegionBoundaryEdge R e then μ ⟨e, h⟩ else ⟨0, hpos e⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    funext e
    simp [regionBoundaryLabel, e.property]
  have hx : (regionExteriorMultiplicity A R : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (regionExteriorMultiplicity_ne_zero A R fun e => (hpos e).ne')
  refine ⟨fun μ => (regionExteriorMultiplicity A R : ℂ) / N μ,
    fun μ => div_ne_zero hx (Nat.cast_ne_zero.mpr (hN μ)), fun ζ σ => ?_⟩
  have key : regionBlockedWeight A R (regionBoundaryLabel A R ζ) (fun w => σ w.val) =
        N (regionBoundaryLabel A R ζ) * regionGlobalWeight A R ζ σ := by
    let g : VirtualConfig A → ℂ := fun ω =>
      regionVertexWeight A R ((regionInternalBonds Γ R).piecewise ω ζ) σ
    let ind : VirtualConfig A → ℂ := fun ω =>
      if regionBoundaryLabel A R ω = regionBoundaryLabel A R ζ then 1 else 0
    have h1 : regionBlockedWeight A R (regionBoundaryLabel A R ζ) (fun w => σ w.val) =
        ∑ ω, g ω * ind ω := by
      rw [regionBlockedWeight, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : regionBoundaryLabel A R ω = regionBoundaryLabel A R ζ
      · simp only [ite_eq_left h, ind, mul_one, g]
        rw [Finset.prod_coe_sort R fun v => A.component v (fun ie => ω ie.val) (σ v)]
        refine dependsOn_regionVertexWeight A R σ fun e he => ?_
        by_cases h' : e ∈ regionInternalBonds Γ R
        · simp [h']
        · simpa [h'] using congrFun h ⟨e, he.resolve_left h'⟩
      · simp [ind, h]
    rw [h1, ← sum_bondAverage (regionBoundaryBonds Γ R), regionGlobalWeight, bondAverage_mul]
    · unfold bondAverage
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      refine (mul_left_comm _ _ _).trans ((congrArg _ ?_).trans (mul_left_comm _ _ _).symm)
      refine (mul_comm _ _).trans (congrArg (· * _) ?_)
      simp only [N, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, ind]
      refine Finset.sum_congr rfl fun ω' _ => if_congr (Eq.congr_left ?_) rfl rfl
      funext e
      exact Set.piecewise_eq_of_mem _ _ _ e.property
    · intro ω ω' h
      refine congrArg (regionVertexWeight A R · σ) (funext fun e => ?_)
      by_cases h' : e ∈ regionInternalBonds Γ R
      · simp only [Set.piecewise_eq_of_mem _ _ _ h']
        refine h e fun hb => ?_
        rcases hb with hb | hb
        exacts [hb.2 h'.2, hb.1 h'.1]
      · simp only [Set.piecewise_eq_of_notMem _ _ _ h']
  rw [regionBlockedWeight_eq_exterior_mul_openRegionWeight] at key
  have hN' : (N (regionBoundaryLabel A R ζ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hN _)
  field_simp
  rw [mul_comm, ← key]

omit [Fintype V] in
/-- Every boundary label extends to a global configuration. -/
theorem regionBoundaryLabel_surjective (A : Tensor Γ d) (R : Finset V)
    (hpos : ∀ e, 0 < A.bondDim e) : Function.Surjective (regionBoundaryLabel A R) := by
  intro μ
  refine ⟨fun e => if h : ManyBody.IsRegionBoundaryEdge R e then μ ⟨e, h⟩ else ⟨0, hpos e⟩, ?_⟩
  funext e
  simp [regionBoundaryLabel, e.property]

/-- An injective region determines the coefficients of its global weight. -/
theorem RegionBlockedTensorInjective.eq_zero_of_sum_regionGlobalWeight {A : Tensor Γ d}
    {R : Finset V} (hR : RegionBlockedTensorInjective A R) (hpos : ∀ e, 0 < A.bondDim e)
    {F : VirtualConfig A → (V → Fin d) → ℂ}
    (hF : ∀ σ, DependsOn (fun ζ => F ζ σ) (regionBoundaryBonds Γ R))
    (hF' : ∀ ζ, DependsOn (F ζ) (R : Set V)ᶜ)
    (h0 : ∀ σ, ∑ ζ, F ζ σ * regionGlobalWeight A R ζ σ = 0) (ζ : VirtualConfig A)
    (σ : V → Fin d) : F ζ σ = 0 := by
  classical
  obtain ⟨c, hc, hcw⟩ := exists_regionGlobalWeight_eq A R hpos
  let y : RegionBoundaryConfig A R → ℂ := fun μ =>
    ∑ ξ with regionBoundaryLabel A R ξ = μ, F ξ σ * c μ
  have hy : openRegionMap A R y = 0 := by
    funext τ
    have h := h0 (assembleRegionσ R τ fun w => σ w.val)
    rw [openRegionMap_apply, Pi.zero_apply, ← h,
      ← Finset.sum_fiberwise Finset.univ (regionBoundaryLabel A R)]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    obtain rfl := (Finset.mem_filter.mp hξ).2
    rw [hcw, mul_assoc]
    refine congrArg₂ _ (hF' ξ fun v hv => ?_) (congrArg _ (congrArg _ (funext fun w => ?_)))
    · simp [assembleRegionσ, show v ∉ R from hv]
    · exact (assembleRegionσ_mem R τ _ w).symm
  have hy0 : y = 0 := openRegionMap_injective_of_regionBlockedTensorInjective A R hR
    (hy.trans (map_zero _).symm)
  have h := congrFun hy0 (regionBoundaryLabel A R ζ)
  have hsum : y (regionBoundaryLabel A R ζ) =
      (Finset.univ.filter fun ξ => regionBoundaryLabel A R ξ = regionBoundaryLabel A R ζ).card *
        (F ζ σ * c (regionBoundaryLabel A R ζ)) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_eq_card_nsmul fun ξ hξ => congrArg (· * _) (hF σ fun e he => ?_)
    exact congrFun (Finset.mem_filter.mp hξ).2 ⟨e, he⟩
  rw [hsum, Pi.zero_apply] at h
  refine (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ?_)).resolve_right (hc _)
  exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨ζ, by simp⟩)

/-- For an injective region, a function of the boundary labels vanishes as soon as its product with
the region weight averages to zero over some of the boundary labels, for every configuration of the
region. -/
theorem RegionBlockedTensorInjective.eq_zero_of_bondAverage {A : Tensor Γ d}
    {R : Finset V} (hR : RegionBlockedTensorInjective A R) (hpos : ∀ e, 0 < A.bondDim e)
    {s : Set (Edge Γ)} {F : VirtualConfig A → (V → Fin d) → ℂ}
    (hF : ∀ σ, DependsOn (fun ζ => F ζ σ) (regionBoundaryBonds Γ R))
    (hF' : ∀ ζ, DependsOn (F ζ) (R : Set V)ᶜ)
    (h0 : ∀ σ, bondAverage s (fun ζ => F ζ σ * regionGlobalWeight A R ζ σ) = 0)
    (ζ : VirtualConfig A) (σ : V → Fin d) : F ζ σ = 0 := by
  classical
  -- test against the indicator of the labels of `ζ` on the remaining boundary bonds
  let h : VirtualConfig A → ℂ := fun ξ =>
    if ∀ e ∈ regionBoundaryBonds Γ R, e ∉ s → ξ e = ζ e then 1 else 0
  have hh : DependsOn h (regionBoundaryBonds Γ R \ s) := fun ξ ξ' h' =>
    if_congr (forall_congr' fun e => forall_congr' fun he => forall_congr' fun hs => by
      rw [h' e ⟨he, hs⟩]) rfl rfl
  have h1 := hR.eq_zero_of_sum_regionGlobalWeight hpos (F := fun ξ σ => h ξ * F ξ σ)
    (fun σ ξ ξ' h' => congrArg₂ _ (hh fun e he => h' e he.1) (hF σ h'))
    (fun ξ σ τ h' => congrArg _ (hF' ξ h')) (fun σ => ?_) ζ σ
  · simpa [h] using h1
  · simp only [mul_assoc]
    have hh' : DependsOn h sᶜ := hh.mono Set.inter_subset_right
    rw [← sum_bondAverage s, bondAverage_mul hh', h0]
    simp

end TNLean.PEPS
