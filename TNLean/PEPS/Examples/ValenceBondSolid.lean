/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Region.EdgeMapSubgraph
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FieldSimp

/-!
# Valence-bond ground spaces on a finite graph

A spin `n v / 2` sits at every vertex `v` of a finite simple graph, and every edge carries the
projector onto the highest total spin of its two endpoints. A vector is encoded by a polynomial with
one variable for each vertex. The projector of the edge `uv` annihilates the vector exactly when
`X u - X v` divides the polynomial. Hence the common kernel consists of the multiples of the product
of all these factors, and its dimension is `∏ v, (n v - deg v + 1)` if `deg v ≤ n v` for all `v`. In
particular the ground state is unique when `n v = deg v`.

The projectors are those of the AKLT model, arXiv:2011.12127,
`Papers/2011.12127/TN-Review-main.tex`, lines 2433--2438. The review states the uniqueness on the
square lattice without proof (line 1458); the argument here is not taken from it.
-/

@[expose] public section

open Matrix MvPolynomial ManyBody

namespace TNLean.PEPS.ValenceBond

/-- The projector onto the highest total spin `(m + n) / 2` of a spin `m / 2` and a spin `n / 2`. In
the weight bases its range is spanned by the vectors
`∑_{i + j = k} √(C(m, i) C(n, j)) |i, j⟩`, for `0 ≤ k ≤ m + n`. -/
noncomputable def topSpinProjector (m n : ℕ) :
    Matrix (Fin (m + 1) × Fin (n + 1)) (Fin (m + 1) × Fin (n + 1)) ℂ :=
  .of fun i j ↦ if i.1.val + i.2.val = j.1.val + j.2.val then
    (√(m.choose i.1) : ℂ) * √(n.choose i.2) * (√(m.choose j.1) * √(n.choose j.2)) /
      (m + n).choose (i.1 + i.2) else 0

variable {V : Type*} [Fintype V] [LinearOrder V] (n : V → ℕ)

/-- The projector onto the highest total spin of the vertices `u` and `v`, on all spins. -/
noncomputable def bondProjector (u v : V) :
    Matrix (∀ w, Fin (n w + 1)) (∀ w, Fin (n w + 1)) ℂ :=
  .of fun σ τ ↦ if ∀ w, w ≠ u → w ≠ v → σ w = τ w then
    topSpinProjector (n u) (n v) (σ u, σ v) (τ u, τ v) else 0

/-- The vectors annihilated by the highest-spin projector of every edge. -/
noncomputable def groundSpace (G : SimpleGraph V) : Submodule ℂ ((∀ v, Fin (n v + 1)) → ℂ) :=
  ⨅ (u : V) (v : V) (_ : G.Adj u v), LinearMap.ker (bondProjector n u v).mulVecLin

/-- The polynomial `∑_σ ψ(σ) ∏_v √C(n v, σ v) X_v ^ σ v` of a vector `ψ`. -/
noncomputable def polynomial : ((∀ v, Fin (n v + 1)) → ℂ) →ₗ[ℂ] MvPolynomial V ℂ :=
  Fintype.linearCombination ℂ fun σ ↦
    monomial (Finsupp.equivFunOnFinite.symm fun v ↦ (σ v).val) (∏ v, (√((n v).choose (σ v)) : ℂ))

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The product of the factors `X u - X v` over the edges `uv` of the graph, with `u < v`. -/
noncomputable def edgeProduct : MvPolynomial V ℂ := ∏ e : Edge G, (X e.val.1 - X e.val.2)

omit [Fintype V] in
/-- Identifying `X u` with `X v` detects divisibility by `X u - X v`. -/
private theorem X_sub_X_dvd_iff (u v : V) (f : MvPolynomial V ℂ) :
    (X u - X v) ∣ f ↔ rename (fun w ↦ if w = u then v else w) f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    by_cases h : v = u <;> simp [h]
  · intro h
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {(X u - X v : MvPolynomial V ℂ)})
    have hq : q.comp (rename fun w ↦ if w = u then v else w) = q := by
      refine MvPolynomial.algHom_ext fun w ↦ ?_
      by_cases hw : w = u
      · subst hw
        simpa [q, eq_comm] using (Ideal.Quotient.eq (I := Ideal.span {(X w - X v :
          MvPolynomial V ℂ)})).mpr (Ideal.mem_span_singleton_self _)
      · simp [hw]
    exact (DFunLike.congr_fun hq f).symm.trans ((congrArg q h).trans (map_zero q))

omit [Fintype V] in
/-- Identifying `u` with `v` in an exponent adds the two entries. -/
private theorem mapDomain_eq_iff [Finite V] {u v : V} (huv : u ≠ v) (s t : V →₀ ℕ) :
    s.mapDomain (fun w ↦ if w = u then v else w) = t.mapDomain (fun w ↦ if w = u then v else w) ↔
      (∀ w, w ≠ u → w ≠ v → s w = t w) ∧ s u + s v = t u + t v := by
  have hval (s : V →₀ ℕ) (w : V) : s.mapDomain (fun w ↦ if w = u then v else w) w =
      if w = u then 0 else if w = v then s u + s v else s w := by
    have := Fintype.ofFinite V
    rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp), Finset.sum_apply']
    simp only [Finsupp.single_apply]
    split_ifs with h₁ h₂
    · subst h₁
      exact Finset.sum_eq_zero fun x _ ↦ by split_ifs <;> simp_all
    · subst h₂
      rw [Finset.sum_eq_add u w huv (fun x _ hx ↦ by simp [hx.1, hx.2]) (by simp) (by simp)]
      simp [huv.symm]
    · rw [Finset.sum_eq_single w (fun x _ hx ↦ by split_ifs <;> simp_all) (by simp)]
      simp [h₁]
  simp only [Finsupp.ext_iff, hval]
  refine ⟨fun h ↦ ⟨fun w hu hv ↦ by simpa [hu, hv] using h w, by simpa [huv.symm] using h v⟩,
    fun h w ↦ ?_⟩
  split_ifs with hu hv
  exacts [rfl, h.2, h.1 w hu hv]

/-- One edge: the projector annihilates `ψ` exactly when `X u - X v` divides its polynomial. -/
theorem bondProjector_mulVec_eq_zero_iff {u v : V} (huv : u ≠ v) (ψ : (∀ v, Fin (n v + 1)) → ℂ) :
    bondProjector n u v *ᵥ ψ = 0 ↔ (X u - X v : MvPolynomial V ℂ) ∣ polynomial n ψ := by
  classical
  let r (σ : ∀ v, Fin (n v + 1)) (w : V) : ℂ := √((n w).choose (σ w))
  have hr (σ w) : r σ w ≠ 0 := by
    simpa [r] using (Nat.choose_pos (Nat.lt_succ_iff.mp (σ w).isLt)).ne'
  let e (σ : ∀ v, Fin (n v + 1)) : V →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v ↦ (σ v).val
  let R (σ τ : ∀ v, Fin (n v + 1)) : Prop :=
    (∀ w, w ≠ u → w ≠ v → σ w = τ w) ∧ (σ u).val + σ v = τ u + τ v
  have hR (σ τ) : (e σ).mapDomain (fun w ↦ if w = u then v else w) =
      (e τ).mapDomain (fun w ↦ if w = u then v else w) ↔ R σ τ := by
    rw [mapDomain_eq_iff huv]
    simp [e, R, Fin.ext_iff]
  have hcoeff (m) : (rename (fun w ↦ if w = u then v else w) (polynomial n ψ)).coeff m =
      ∑ τ, if (e τ).mapDomain (fun w ↦ if w = u then v else w) = m then ψ τ * ∏ w, r τ w
        else 0 := by
    simp [polynomial, Fintype.linearCombination_apply, rename_monomial, coeff_monomial,
      e, r]
  let S : Finset V := (Finset.univ.erase u).erase v
  have hprod (σ) : ∏ w, r σ w = r σ u * r σ v * ∏ w ∈ S, r σ w := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩), mul_assoc]
  have hP (σ) : (bondProjector n u v *ᵥ ψ) σ =
      r σ u * r σ v / ((n u + n v).choose (σ u + σ v) * ∏ w ∈ S, r σ w) *
        (rename (fun w ↦ if w = u then v else w) (polynomial n ψ)).coeff
          ((e σ).mapDomain fun w ↦ if w = u then v else w) := by
    rw [hcoeff, Finset.mul_sum, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hiff := (eq_comm.trans (hR σ τ))
    by_cases h : R σ τ
    · have hS : ∏ w ∈ S, r σ w = ∏ w ∈ S, r τ w := Finset.prod_congr rfl fun w hw ↦ by
        simp only [S, Finset.mem_erase] at hw
        simp only [r, h.1 w hw.2.1 hw.1]
      have hS0 : ∏ w ∈ S, r τ w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ ↦ hr τ w
      rw [ite_eq_left (hiff.mpr h), bondProjector, of_apply, ite_eq_left h.1, topSpinProjector,
        of_apply,        ite_eq_left h.2, hprod, hS]
      change r σ u * r σ v * (r τ u * r τ v) / _ * _ = _
      field_simp
    · rw [ite_eq_right (mt hiff.mp h), mul_zero, bondProjector, of_apply]
      split_ifs with h₁
      · rw [topSpinProjector, of_apply, ite_eq_right fun h₂ ↦ h ⟨h₁, h₂⟩, zero_mul]
      · exact zero_mul _
  rw [X_sub_X_dvd_iff]
  constructor
  · intro h
    refine MvPolynomial.ext _ _ fun m ↦ ?_
    change _ = (0 : ℂ)
    by_cases hm : ∃ σ, (e σ).mapDomain (fun w ↦ if w = u then v else w) = m
    · obtain ⟨σ, rfl⟩ := hm
      have h0 := (hP σ).symm.trans (congrFun h σ)
      refine (mul_eq_zero.mp h0).resolve_left (div_ne_zero (mul_ne_zero (hr σ u) (hr σ v))
        (mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun w _ ↦ hr σ w)))
      exact_mod_cast (Nat.choose_pos (by have := (σ u).isLt; have := (σ v).isLt; omega)).ne'
    · rw [hcoeff]
      exact Finset.sum_eq_zero fun τ _ ↦ ite_eq_right fun h ↦ hm ⟨τ, h⟩
  · intro h
    ext σ
    rw [hP, h]
    exact mul_zero _

/-- The product of the edge factors divides a polynomial as soon as every factor does. -/
private theorem edgeProduct_dvd_iff (f : MvPolynomial V ℂ) :
    edgeProduct G ∣ f ↔ ∀ e : Edge G, (X e.val.1 - X e.val.2) ∣ f := by
  classical
  refine ⟨fun h e ↦ (Finset.dvd_prod_of_mem _ (Finset.mem_univ e)).trans h, fun h ↦ ?_⟩
  suffices ∀ S : Finset (Edge G), ∏ e ∈ S, (X e.val.1 - X e.val.2 : MvPolynomial V ℂ) ∣ f from
    this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert e S he ih =>
    obtain ⟨g, rfl⟩ := ih
    rw [Finset.prod_insert he, mul_comm]
    refine mul_dvd_mul_left _ ((X_sub_X_dvd_iff _ _ _).mpr ?_)
    have h0 := (X_sub_X_dvd_iff _ _ _).mp (h e)
    rw [map_mul, map_prod] at h0
    refine (mul_eq_zero.mp h0).resolve_left (Finset.prod_ne_zero_iff.mpr fun a ha h1 ↦ he ?_)
    rw [map_sub, rename_X, rename_X, sub_eq_zero] at h1
    have h2 := X_injective h1
    have hlt := a.property.1
    have hlt' := e.property.1
    have hae : a = e := by
      apply Subtype.ext
      apply Prod.ext <;> split_ifs at h2 <;> grind
    exact hae ▸ ha

/-- The ground space consists of the vectors whose polynomial is a multiple of the product of all
edge factors. -/
theorem mem_groundSpace_iff (ψ : (∀ v, Fin (n v + 1)) → ℂ) :
    ψ ∈ groundSpace n G ↔ edgeProduct G ∣ polynomial n ψ := by
  simp only [groundSpace, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply,
    edgeProduct_dvd_iff]
  constructor
  · exact fun h e ↦ (bondProjector_mulVec_eq_zero_iff n e.property.1.ne ψ).mp
      (h _ _ e.property.2)
  · intro h u v huv
    rw [bondProjector_mulVec_eq_zero_iff n huv.ne]
    rcases lt_or_gt_of_ne huv.ne with hlt | hlt
    · exact h ⟨(u, v), hlt, huv⟩
    · rw [← neg_sub, neg_dvd]
      exact h ⟨(v, u), hlt, huv.symm⟩

omit [Fintype V] in
private theorem degreeOf_X_sub_X {u v : V} (huv : u ≠ v) (w : V) :
    degreeOf w (X u - X v : MvPolynomial V ℂ) = if u = w ∨ v = w then 1 else 0 := by
  apply le_antisymm
  · refine (degreeOf_sub_le _ _ _).trans ?_
    rw [degreeOf_X, degreeOf_X]
    split_ifs <;> simp_all
  · split_ifs with h
    · have hc : ∀ x, x = u ∨ x = v →
          Finsupp.single x 1 ∈ (X u - X v : MvPolynomial V ℂ).support := by
        rintro x (rfl | rfl) <;>
          simp [mem_support_iff, coeff_X, Finsupp.single_left_inj, huv, huv.symm]
      simpa using monomial_le_degreeOf w (hc w (by tauto))
    · exact Nat.zero_le _

private theorem edgeProduct_ne_zero : edgeProduct G ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun e _ ↦
    sub_ne_zero.mpr fun h ↦ e.property.1.ne (X_injective h)

private theorem degreeOf_edgeProduct (v : V) : degreeOf v (edgeProduct G) = G.degree v := by
  classical
  rw [edgeProduct, degreeOf_prod_eq _ _ fun e _ ↦ sub_ne_zero.mpr fun h ↦
    e.property.1.ne (X_injective h), Finset.sum_congr rfl fun e _ ↦
    degreeOf_X_sub_X e.property.1.ne v, ← Finset.card_filter, ← card_incidentEdge,
    Fintype.card_subtype]

private theorem coeff_polynomial (ψ : (∀ v, Fin (n v + 1)) → ℂ) (m : V →₀ ℕ) :
    (polynomial n ψ).coeff m = ∑ σ, if (Finsupp.equivFunOnFinite.symm fun v ↦ (σ v).val) = m then
      ψ σ * ∏ v, (√((n v).choose (σ v)) : ℂ) else 0 := by
  classical
  simp [polynomial, Fintype.linearCombination_apply, coeff_monomial]

private theorem coeff_polynomial_config (ψ : (∀ v, Fin (n v + 1)) → ℂ) (σ : ∀ v, Fin (n v + 1)) :
    (polynomial n ψ).coeff (Finsupp.equivFunOnFinite.symm fun v ↦ (σ v).val) =
      ψ σ * ∏ v, (√((n v).choose (σ v)) : ℂ) := by
  rw [coeff_polynomial, Finset.sum_eq_single σ (fun τ _ hτ ↦ ite_eq_right fun h ↦ hτ ?_) (by simp),
    ite_eq_left rfl]
  funext v
  exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) v)

omit [LinearOrder V] in
private theorem prod_sqrt_choose_ne_zero (σ : ∀ v, Fin (n v + 1)) :
    ∏ v, (√((n v).choose (σ v)) : ℂ) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ ↦ by
    simpa using (Nat.choose_pos (Nat.lt_succ_iff.mp (σ v).isLt)).ne'

/-- A vector is determined by its polynomial. -/
theorem polynomial_injective : Function.Injective (polynomial n) := fun ψ φ h ↦ funext fun σ ↦
  mul_right_cancel₀ (prod_sqrt_choose_ne_zero n σ) <| by
    rw [← coeff_polynomial_config, h, coeff_polynomial_config]

/-- The polynomials of vectors are those whose degree in `X v` is at most `n v` for every `v`. -/
theorem mem_range_polynomial_iff (f : MvPolynomial V ℂ) :
    f ∈ LinearMap.range (polynomial n) ↔ ∀ v, degreeOf v f ≤ n v := by
  classical
  constructor
  · rintro ⟨ψ, rfl⟩ v
    rw [degreeOf_le_iff]
    intro m hm
    rw [mem_support_iff, coeff_polynomial] at hm
    obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    obtain ⟨rfl, -⟩ := ite_ne_right_iff.mp hσ
    exact Nat.lt_succ_iff.mp (σ v).isLt
  · intro h
    refine ⟨fun σ ↦ f.coeff (Finsupp.equivFunOnFinite.symm fun v ↦ (σ v).val) /
      ∏ v, (√((n v).choose (σ v)) : ℂ), MvPolynomial.ext _ _ fun m ↦ ?_⟩
    by_cases hm : ∀ v, m v ≤ n v
    · have hσ : m = Finsupp.equivFunOnFinite.symm fun v ↦
          ((⟨m v, Nat.lt_succ_of_le (hm v)⟩ : Fin (n v + 1)) : ℕ) := by ext; simp
      rw [hσ, coeff_polynomial_config, div_mul_cancel₀ _ (prod_sqrt_choose_ne_zero n _)]
    · rw [coeff_polynomial, Finset.sum_eq_zero fun σ _ ↦ ite_eq_right fun h' ↦ hm fun v ↦ by
        rw [← h']; exact Nat.lt_succ_iff.mp (σ v).isLt]
      refine (notMem_support_iff.mp fun hmem ↦ hm fun v ↦ ?_).symm
      exact (degreeOf_le_iff.mp (h v)) m hmem

/-- The polynomials of ground states are the products of the edge factors with the polynomials whose
degree in `X v` is at most `n v - deg v`. -/
theorem map_polynomial_groundSpace (h : ∀ v, G.degree v ≤ n v) :
    (groundSpace n G).map (polynomial n) =
      (LinearMap.range (polynomial fun v ↦ n v - G.degree v)).map
        (LinearMap.mulLeft ℂ (edgeProduct G)) := by
  ext f
  simp only [Submodule.mem_map, mem_range_polynomial_iff, mem_groundSpace_iff,
    LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨ψ, ⟨g, hg⟩, rfl⟩
    refine ⟨g, fun v ↦ ?_, hg.symm⟩
    by_cases hg0 : g = 0
    · simp [hg0]
    have hd := (mem_range_polynomial_iff n _).mp ⟨ψ, rfl⟩ v
    rw [hg, degreeOf_mul_eq (edgeProduct_ne_zero G) hg0, degreeOf_edgeProduct] at hd
    omega
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨ψ, hψ⟩ := (mem_range_polynomial_iff n (edgeProduct G * g)).mpr fun v ↦
      (degreeOf_mul_le _ _ _).trans <| by
        rw [degreeOf_edgeProduct]
        have := hg v
        have := h v
        omega
    exact ⟨ψ, ⟨g, hψ⟩, hψ⟩

/-- The dimension of the ground space when every spin is at least half the degree of its vertex. -/
theorem finrank_groundSpace (h : ∀ v, G.degree v ≤ n v) :
    Module.finrank ℂ (groundSpace n G) = ∏ v, (n v - G.degree v + 1) := by
  rw [((groundSpace n G).equivMapOfInjective _ (polynomial_injective n)).finrank_eq,
    map_polynomial_groundSpace n G h,
    ← (Submodule.equivMapOfInjective _ (mul_right_injective₀ (edgeProduct_ne_zero G)) _).finrank_eq,
    LinearMap.finrank_range_of_inj (polynomial_injective _)]
  simp

/-- There is no common zero-energy state when some spin is less than half the degree. -/
theorem groundSpace_eq_bot {v : V} (h : n v < G.degree v) : groundSpace n G = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun ψ hψ ↦ ?_
  by_contra h0
  obtain ⟨g, hg⟩ := (mem_groundSpace_iff n G ψ).mp hψ
  have hne : polynomial n ψ ≠ 0 := fun h1 ↦
    h0 (polynomial_injective n (h1.trans (map_zero _).symm))
  have hd := (mem_range_polynomial_iff n _).mp ⟨ψ, rfl⟩ v
  rw [hg, degreeOf_mul_eq (edgeProduct_ne_zero G) (right_ne_zero_of_mul (hg ▸ hne)),
    degreeOf_edgeProduct] at hd
  omega

/-- **Uniqueness of the valence-bond ground state.** When the spin at every vertex is half its
degree, the ground space is one-dimensional. -/
theorem finrank_groundSpace_eq_one (h : ∀ v, n v = G.degree v) :
    Module.finrank ℂ (groundSpace n G) = 1 := by
  rw [finrank_groundSpace n G fun v ↦ (h v).ge]
  simp [h]

end TNLean.PEPS.ValenceBond
