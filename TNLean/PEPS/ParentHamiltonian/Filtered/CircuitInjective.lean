/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.BellPreparation
public import TNLean.PEPS.ParentHamiltonian.Filtered.CircuitBell
public import TNLean.PEPS.ParentHamiltonian.Filtered.InjectiveConstraints
public import TNLean.PEPS.ParentHamiltonian.Injective.PolarRepresentation

/-!
# Preparation of injective PEPS

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570), Eqs. (1)-(3) for
injective PEPS. The virtual registers at a vertex form one site and the filters are the normalized
positive polar factors of the site tensors, one for each vertex; they commute because they act on
different sites. The circuit prepares the filtered product of Bell pairs, and the product of the
local isometries `U_v` of the polar decomposition maps it to the normalized PEPS vector.

The hypotheses on the lattice are the polynomial growth of its balls only; the bounded range of the
filters and of the constraints follows.

## Main results

* `VertexBell.filters` — the filters of an injective PEPS.
* `VertexBell.embedding_filteredState` — Eq. (3): the PEPS vector from the filtered Bell pairs.
* `VertexBell.exists_preparation_gateCount`, `VertexBell.exists_preparation_depth` — Eqs. (1), (2).
-/

@[expose] public section

open Matrix ManyBody TNLean.PEPS.CommutingFilters
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS.VertexBell

section Filters

variable {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}
  (A : Tensor Γ d) (hA : IsVertexInjective A) {N : ℕ} (σ : Fin N ≃ V)

/-- The normalized positive polar factors of the site tensors, in the order `σ` of the vertices. -/
def filters : CommutingFilters (LocalVirtualConfig A) (fun n ↦ {σ n}) where
  term n := placeAt (X := LocalVirtualConfig A) (σ n)
    (Polar.scale A (σ n) • Polar.weight A (σ n))
  mem n := placeAt_mem_supportedOperators (X := LocalVirtualConfig A) _ _
  positive n := by
    have h := (Polar.contraction A hA (σ n)).1
    refine (posSemidef_placeAt (X := LocalVirtualConfig A) h.posSemidef).posDef_iff_isUnit.mpr ?_
    refine IsUnit.of_mul_eq_one (placeAt (X := LocalVirtualConfig A) (σ n)
      (Polar.scale A (σ n) • Polar.weight A (σ n))⁻¹) ?_
    rw [← placeAt_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h.isUnit), placeAt_one]
  commute m n := by
    by_cases h : m = n
    · subst h; exact Commute.refl _
    · exact commute_of_mem_supportedOperators_of_disjoint
        (placeAt_mem_supportedOperators (X := LocalVirtualConfig A) _ _)
        (placeAt_mem_supportedOperators (X := LocalVirtualConfig A) _ _)
        (Finset.disjoint_singleton.mpr (σ.injective.ne h))

/-- The filters are between `q₀` and `1` if the normalized site tensors are. -/
theorem filters_isBounded {q₀ : ℝ} (hq0 : 0 < q₀)
    (hq : ∀ v, q₀ • 1 ≤ Polar.scale A v • Polar.weight A v) :
    (filters A hA σ).IsBounded q₀ where
  pos := hq0
  le_one n := by
    have h := placeAt_le_placeAt (X := LocalVirtualConfig A) (Polar.contraction A hA (σ n)).2
    rw [placeAt_one] at h
    exact Matrix.le_iff.mp h
  ge n := by
    have h := placeAt_le_placeAt (X := LocalVirtualConfig A) (hq (σ n))
    rw [← Complex.coe_smul, placeAt_smul, placeAt_one] at h
    exact Matrix.le_iff.mp h

/-- The product of the filters is the tensor product of the polar factors. -/
theorem filters_product : (filters A hA σ).product Finset.univ =
    piKronecker fun v ↦ Polar.scale A v • Polar.weight A v := by
  have h : ∀ s : Finset (Fin N), (filters A hA σ).product s =
      piKronecker fun v ↦ if σ.symm v ∈ s then Polar.scale A v • Polar.weight A v else 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ite_false, piKronecker_one]
      exact Finset.noncommProd_empty _ _
    | insert n s hn ih =>
      have h1 : (filters A hA σ).product (insert n s) =
          (filters A hA σ).term n * (filters A hA σ).product s :=
        Finset.noncommProd_insert_of_notMem _ _ _ _ hn
      rw [h1, ih]
      change placeAt (X := LocalVirtualConfig A) _ _ * _ = _
      rw [placeAt_eq_piKronecker, piKronecker_mul]
      refine congrArg _ (funext fun v ↦ ?_)
      by_cases hv : v = σ n
      · subst hv
        simp [hn]
      · have h2 : σ.symm v ≠ n := fun h ↦ hv (by rw [← h, Equiv.apply_symm_apply])
        rw [Function.update_of_ne hv, one_mul]
        simp only [Finset.mem_insert, h2, false_or]
  rw [h]
  simp only [Finset.mem_univ, ite_true]

private theorem regionPhysicalMap_univ {In Out : V → Type*} [∀ v, Fintype (In v)]
    (B : (v : V) → Matrix (Out v) (In v) ℂ) (x : ((v : V) → In v) → ℂ) (τ : (v : V) → Out v) :
    regionPhysicalMap Finset.univ B (fun z ↦ x fun v ↦ z ⟨v, Finset.mem_univ v⟩)
      (fun w ↦ τ w.val) = (piKronecker B *ᵥ x) τ := by
  let e : ((w : {w : V // w ∈ Finset.univ}) → In w.val) ≃ ((v : V) → In v) :=
    { toFun := fun z v ↦ z ⟨v, Finset.mem_univ v⟩
      invFun := fun z w ↦ z w.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Fintype.sum_equiv e _ _ fun z ↦ ?_
  change (∏ w : {w : V // w ∈ Finset.univ}, B w.val (τ w.val) (z w)) * _ =
    (∏ v, B v (τ v) (z ⟨v, Finset.mem_univ v⟩)) * _
  congr 1
  exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ fun _ ↦ rfl

/-- The PEPS vector as an element of the Hilbert space. -/
def pepsVector : EuclideanSpace ℂ (V → Fin d) := WithLp.toLp 2 (stateCoeff A)

/-- The product `⨂ U_v` of the polar isometries. -/
def embedding (φ : EuclideanSpace ℂ (VertexSites A)) : EuclideanSpace ℂ (V → Fin d) :=
  WithLp.toLp 2 (piKronecker (Polar.embedding A) *ᵥ φ.ofLp)

include hA in
/-- The product of the polar isometries preserves the norm. -/
theorem norm_embedding (φ : EuclideanSpace ℂ (VertexSites A)) : ‖embedding A φ‖ = ‖φ‖ := by
  have hU : (piKronecker (Polar.embedding A))ᴴ * piKronecker (Polar.embedding A) = 1 := by
    have h : ∀ v, (Polar.embedding A v)ᴴ * Polar.embedding A v = 1 :=
      Polar.embedding_isometry A hA
    simp only [conjTranspose_piKronecker, piKronecker_mul, h, piKronecker_one]
  have h1 : ∀ {n : Type _} [Fintype n] (x : EuclideanSpace ℂ n),
      ((‖x‖ ^ 2 : ℝ) : ℂ) = star x.ofLp ⬝ᵥ x.ofLp := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
  have h2 : ((‖embedding A φ‖ ^ 2 : ℝ) : ℂ) = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1, h1]
    change star (piKronecker (Polar.embedding A) *ᵥ φ.ofLp) ⬝ᵥ
      (piKronecker (Polar.embedding A) *ᵥ φ.ofLp) = _
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU, vecMul_one]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (Complex.ofReal_injective h2)

/-- **Eq. (3) of arXiv:1508.00570v2 for injective PEPS.** The local isometries map the normalized
filtered product of Bell pairs to the normalized PEPS vector. -/
theorem embedding_filteredState (hD : ∀ e, 0 < A.bondDim e) :
    embedding A ((filters A hA σ).filteredState (bellState A)) =
      ((‖pepsVector A‖⁻¹ : ℝ) : ℂ) • pepsVector A := by
  obtain ⟨r, hr, h⟩ := Polar.scaled_reconstruct A
  set y := toEuclideanCLM (𝕜 := ℂ) ((filters A hA σ).product Finset.univ) (bellState A) with hy
  have hb : 0 < ‖bellVector A‖ := norm_pos_iff.mpr (bellVector_ne_zero A hD)
  have hsmul : ∀ (c : ℂ) x, embedding A (c • x) = c • embedding A x := fun c x ↦ by
    apply WithLp.ofLp_injective
    exact mulVec_smul _ _ _
  have h1 : embedding A y = ((‖bellVector A‖⁻¹ * r : ℝ) : ℂ) • pepsVector A := by
    have h2 : y = ((‖bellVector A‖⁻¹ : ℝ) : ℂ) • WithLp.toLp 2
        ((piKronecker fun v ↦ Polar.scale A v • Polar.weight A v) *ᵥ (bellVector A).ofLp) := by
      rw [hy, filters_product, bellState, map_smul]; rfl
    rw [h2, hsmul, Complex.ofReal_mul, mul_smul]
    congr 1
    apply WithLp.ofLp_injective
    funext τ
    have h3 := congrFun h fun w ↦ τ w.val
    have h4 : regionPhysicalMap Finset.univ (fun v ↦ Polar.scale A v • Polar.weight A v)
        (Polar.bell A) = fun z ↦ ((piKronecker fun v ↦ Polar.scale A v • Polar.weight A v) *ᵥ
          (bellVector A).ofLp) fun v ↦ z ⟨v, Finset.mem_univ v⟩ := by
      funext z
      exact regionPhysicalMap_univ (fun v ↦ Polar.scale A v • Polar.weight A v)
        (bellVector A).ofLp fun v ↦ z ⟨v, Finset.mem_univ v⟩
    rw [h4] at h3
    exact (regionPhysicalMap_univ (Polar.embedding A) _ τ).symm.trans h3
  have hc : 0 < ‖bellVector A‖⁻¹ * r := by positivity
  have h5 : ‖y‖ = ‖bellVector A‖⁻¹ * r * ‖pepsVector A‖ := by
    rw [← norm_embedding A hA, h1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  change embedding A (((‖y‖⁻¹ : ℝ) : ℂ) • y) = _
  rw [hsmul, h1, smul_smul, ← Complex.ofReal_mul, h5]
  congr 2
  rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

end Filters

section Geometry

variable {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {N : ℕ}
  (σ : Fin N ≃ V)

private theorem card_incident_le {κ D : ℕ} (hball : ∀ v r, (ball Γ v r).card ≤ κ * (r + 1) ^ D)
    (v : V) : (Finset.univ.filter fun e : Edge Γ ↦ v ∈ edgePairRegion e).card ≤ κ * 2 ^ D := by
  classical
  refine le_trans ?_ (hball v 1)
  refine Finset.card_le_card_of_injOn (fun e ↦ if e.val.1 = v then e.val.2 else e.val.1)
    (fun e he ↦ ?_) fun e he f hf h ↦ ?_
  · have he' := (Finset.mem_filter.mp he).2
    simp only [edgePairRegion, Finset.mem_insert, Finset.mem_singleton] at he'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases h1 : e.val.1 = v
    · simp only [h1, ite_true]
      exact ((SimpleGraph.edist_eq_one_iff_adj).mpr (h1 ▸ e.property.2)).le
    · simp only [h1, ite_false]
      have h2 : v = e.val.2 := by tauto
      exact ((SimpleGraph.edist_eq_one_iff_adj).mpr (h2 ▸ e.property.2.symm)).le
  · have he' := (Finset.mem_filter.mp he).2
    have hf' := (Finset.mem_filter.mp hf).2
    simp only [edgePairRegion, Finset.mem_insert, Finset.mem_singleton] at he' hf'
    have he2 := e.property.1
    have hf2 := f.property.1
    apply Subtype.ext
    by_cases h1 : e.val.1 = v <;> by_cases h2 : f.val.1 = v <;>
      simp only [h1, h2, ite_true, ite_false] at h
    · exact Prod.ext (h1.trans h2.symm) h
    · have h3 : v = f.val.2 := by tauto
      rw [h1, h] at he2
      rw [← h3] at hf2
      exact absurd he2 (lt_asymm hf2)
    · have h3 : v = e.val.2 := by tauto
      rw [h2, ← h] at hf2
      rw [← h3] at he2
      exact absurd he2 (lt_asymm hf2)
    · have h3 : v = e.val.2 := by tauto
      have h4 : v = f.val.2 := by tauto
      exact Prod.ext h (h3.symm.trans h4)

omit [Fintype V] [DecidableRel Γ.Adj] in
private theorem mem_touching (e : Edge Γ) (n : Fin N) :
    n ∈ touching (fun n ↦ ({σ n} : Finset V)) (edgePairRegion e) ↔ σ n ∈ edgePairRegion e := by
  simp [touching, or_iff_not_imp_left]

omit [Fintype V] [DecidableRel Γ.Adj] in
private theorem region_ends (e : Edge Γ) :
    region (fun n ↦ ({σ n} : Finset V)) (edgePairRegion e) = edgePairRegion e := by
  refine Finset.union_eq_left.mpr (Finset.biUnion_subset.mpr fun n hn ↦ ?_)
  exact Finset.singleton_subset_iff.mpr ((mem_touching σ e n).mp hn)

omit [Fintype V] [DecidableRel Γ.Adj] in
private theorem card_ends_le (e : Edge Γ) : (edgePairRegion e).card ≤ 2 := Finset.card_le_two

/-- One filter at each vertex and one constraint on each edge have bounded range. -/
theorem boundedGeometry {κ D : ℕ} (hball : ∀ v r, (ball Γ v r).card ≤ κ * (r + 1) ^ D) :
    BoundedGeometry Γ (fun n ↦ ({σ n} : Finset V)) (edgePairRegion (G := Γ)) (κ * 2 ^ D + 2) where
  card_touching e := by
    refine le_trans ?_ ((card_ends_le e).trans (Nat.le_add_left _ _))
    exact Finset.card_le_card_of_injOn σ (fun n hn ↦ (mem_touching σ e n).mp hn)
      σ.injective.injOn
  card_touched n := by
    simp only [mem_touching]
    exact (card_incident_le hball (σ n)).trans (Nat.le_add_right _ _)
  card_region e := by
    rw [region_ends]; exact (card_ends_le e).trans (Nat.le_add_left _ _)
  card_site v := by
    simp only [region_ends]
    exact (card_incident_le hball v).trans (Nat.le_add_right _ _)
  diam_region e x hx y hy := by
    rw [region_ends] at hx hy
    have h1 : (1 : ℕ∞) ≤ (κ * 2 ^ D + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 1 _
    have h2 : Γ.edist e.val.1 e.val.2 = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr e.property.2
    simp only [edgePairRegion, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rw [SimpleGraph.edist_self]; exact zero_le
    · rw [h2]; exact h1
    · rw [SimpleGraph.edist_comm, h2]; exact h1
    · rw [SimpleGraph.edist_self]; exact zero_le
  touching_nonempty e :=
    ⟨σ.symm e.val.1, (mem_touching σ e _).mpr (by simp [edgePairRegion])⟩

omit [DecidableRel Γ.Adj] in
theorem polynomialGeometry {κ D : ℕ} (hball : ∀ v r, (ball Γ v r).card ≤ κ * (r + 1) ^ D) :
    PolynomialGeometry Γ (fun n ↦ ({σ n} : Finset V)) (κ * 2 ^ D + 2) D where
  card_ball v r := (hball v r).trans (Nat.mul_le_mul_right _
    ((Nat.le_mul_of_pos_right κ (by positivity)).trans (Nat.le_add_right _ _)))
  card_support n := by simp
  card_filters v := by
    refine le_trans (Finset.card_le_one.mpr fun m hm n hn ↦ ?_) (Nat.le_add_left 1 _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hm hn
    exact σ.injective (hm.symm.trans hn)

end Geometry

/-- **Gate count for injective PEPS**, Eq. (1) of arXiv:1508.00570v2. An injective PEPS on a graph
with `N` vertices and polynomially growing balls is, up to the local isometries `U_v` and within the
error `ε`, prepared from the Bell pairs by `O(N polylog(N/ε))` gates if the parent Hamiltonians of
the first `n` filters have the gap `δ` for `1 ≤ n < N`. -/
theorem exists_preparation_gateCount {q₀ δ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ ≤ 1) (hδ : 0 < δ)
    (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ {V : Type} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
      (_ : ∀ v r, (ball Γ v r).card ≤ κ * (r + 1) ^ D) (A : Tensor Γ d)
      (hA : IsVertexInjective A) (_ : ∀ e, 0 < A.bondDim e)
      (_ : ∀ v, q₀ • 1 ≤ Polar.scale A v • Polar.weight A v) {N : ℕ} (_ : 1 ≤ N) (σ : Fin N ≃ V)
      (_ : ∀ n, 1 ≤ n → n < N → IsGapped (((filters A hA σ).interpolate
        (prefixStage N n)).parent (constraints A)).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1),
      ∃ φ, embedding A φ = ((‖pepsVector A‖⁻¹ : ℝ) : ℂ) • pepsVector A ∧
        IsPreparedWithin (bellState A) φ ε
          (C * N * (1 + Real.log (N / ε)) ^ k) (C * N * (1 + Real.log (N / ε)) ^ k)
          (C * N * (1 + Real.log (N / ε)) ^ k) := by
  obtain ⟨C, k, hC, h⟩ := CommutingFilters.exists_preparation_gateCount hq0 hq1
    (lt_min hδ one_pos) (κ * 2 ^ D + 2) D (d := d) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  refine ⟨C, k, hC, ?_⟩
  intro V _ _ Γ _ hball A hA hD hq N hN σ hgap ε hε hε1
  refine ⟨_, embedding_filteredState A hA σ hD, h hN Γ (boundedGeometry σ hball)
    (polynomialGeometry σ hball) (Polar.virtual_dimension_le A hA) _
    (filters_isBounded A hA σ hq0 hq) (constraints A) (constraints_positive A)
    (constraints_norm_le A) (bellState A) (bellState_norm A hD) (constraints_kernel_eq_span A hD)
    (fun n hn ↦ ?_) ε hε hε1⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have h1 : (((filters A hA σ).interpolate (prefixStage N 0)).parent
        (constraints A)).hamiltonian = (constraints A).hamiltonian :=
      Finset.sum_congr rfl fun e _ ↦ parent_prefixStage_zero _ _ e
    rw [h1]
    exact (isGapped_sum A hD).mono (min_le_right _ _)
  · exact (hgap n hn0 hn).mono (min_le_left _ _)

/-- **Gate count and depth for injective PEPS**, Eqs. (1), (2) of arXiv:1508.00570v2: depth
`O(polylog(N/ε))` if the parent Hamiltonians of all nonempty sets of filters have the gap `δ`. -/
theorem exists_preparation_depth {q₀ δ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ ≤ 1) (hδ : 0 < δ)
    (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ {V : Type} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
      (_ : ∀ v r, (ball Γ v r).card ≤ κ * (r + 1) ^ D) (A : Tensor Γ d)
      (hA : IsVertexInjective A) (_ : ∀ e, 0 < A.bondDim e)
      (_ : ∀ v, q₀ • 1 ≤ Polar.scale A v • Polar.weight A v) {N : ℕ} (_ : 1 ≤ N) (σ : Fin N ≃ V)
      (_ : ∀ s : Finset (Fin N), s.Nonempty → IsGapped (((filters A hA σ).interpolate
        (onFilters s)).parent (constraints A)).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1),
      ∃ φ, embedding A φ = ((‖pepsVector A‖⁻¹ : ℝ) : ℂ) • pepsVector A ∧
        IsPreparedWithin (bellState A) φ ε
          (C * N * (1 + Real.log (N / ε)) ^ k) (C * (1 + Real.log (N / ε)) ^ k)
          (C * N * (1 + Real.log (N / ε)) ^ k) := by
  obtain ⟨C, k, hC, h⟩ := CommutingFilters.exists_preparation_depth hq0 hq1
    (lt_min hδ one_pos) (κ * 2 ^ D + 2) D (d := d) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  refine ⟨C, k, hC, ?_⟩
  intro V _ _ Γ _ hball A hA hD hq N hN σ hgap ε hε hε1
  refine ⟨_, embedding_filteredState A hA σ hD, h hN Γ (boundedGeometry σ hball)
    (polynomialGeometry σ hball) (Polar.virtual_dimension_le A hA) _
    (filters_isBounded A hA σ hq0 hq) (constraints A) (constraints_positive A)
    (constraints_norm_le A) (bellState A) (bellState_norm A hD) (constraints_kernel_eq_span A hD)
    (fun s ↦ ?_) ε hε hε1⟩
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h1 : (((filters A hA σ).interpolate (onFilters ∅)).parent
        (constraints A)).hamiltonian = (constraints A).hamiltonian := by
      rw [onFilters_empty]
      exact Finset.sum_congr rfl fun e _ ↦ parent_prefixStage_zero _ _ e
    rw [h1]
    exact (isGapped_sum A hD).mono (min_le_right _ _)
  · exact (hgap s hs).mono (min_le_left _ _)

end TNLean.PEPS.VertexBell
