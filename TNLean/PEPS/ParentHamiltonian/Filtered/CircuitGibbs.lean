/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import TNLean.PEPS.ParentHamiltonian.Filtered.CircuitBell
public import TNLean.PEPS.ParentHamiltonian.GibbsPurification

/-!
# Preparation of Gibbs states of commuting Hamiltonians

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570), Eqs. (1)-(4). Every
system site `v` is paired with an ancilla. The filters `Q_λ = e^{-β h_λ / 2}` act on the system
sites; before Eq. (3) the source normalizes `q₀ ≤ Q_λ ≤ 1`, which is achieved by the shift
`h_λ ↦ h_λ + ‖h_λ‖` and does not change the Gibbs state. The normalized filtered state has the
marginal `e^{-β H} / tr e^{-β H}` on the system sites, and it is prepared by a circuit with
`O(N polylog(N/ε))` gates and depth `O(polylog(N/ε))`.

## Main results

* `Gibbs.filters` — the filters on the system sites, `Gibbs.filters_isBounded` — their bounds.
* `Gibbs.systemMarginal_filteredState` — Eq. (4) for the prepared state.
* `Gibbs.exists_preparation_gateCount`, `Gibbs.exists_preparation_depth` — Eqs. (1), (2).
-/

@[expose] public section

open Matrix ManyBody NormedSpace TNLean.PEPS.Bell TNLean.PEPS.CommutingFilters
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS.Gibbs

variable {V : Type} [Fintype V] [DecidableEq V] {d N : ℕ} {S : Fin N → Finset V}

/-- The system site of the pair `v`. -/
def systemSite (V : Type) : V ↪ (V × Bool) ⊕ Empty :=
  ⟨fun v ↦ .inl (v, false), fun _ _ h ↦ (Prod.mk.inj (Sum.inl_injective h)).1⟩

/-- The configuration with labels `a` of the system sites and `b` of the ancillas. -/
def pairConfig (a b : V → Fin d) : Registers V Empty d
  | .inl (v, false) => a v
  | .inl (v, true) => b v

/-- The reduced density matrix `tr_{ancillas} |φ⟩⟨φ|` on the system sites. -/
def systemMarginal (φ : EuclideanSpace ℂ (Registers V Empty d)) :
    Matrix (V → Fin d) (V → Fin d) ℂ :=
  Matrix.of fun a a' ↦ ∑ b, φ (pairConfig a b) * star (φ (pairConfig a' b))

/-- The filter `e^{-β (h_λ + ‖h_λ‖) / 2}` on the system sites. -/
def localFilter (β : ℝ) (Φ : Interaction (fun _ : V ↦ Fin d) S) (i : Fin N) :
    Matrix (V → Fin d) (V → Fin d) ℂ :=
  exp ((-β / 2) • (shifted Φ (fun j ↦ ‖Φ.term j‖)).term i)

section Filters

variable {Φ : Interaction (fun _ : V ↦ Fin d) S} {β : ℝ}

theorem smul_one_le_localFilter (hβ : 0 ≤ β) (hΦ : ∀ i, (Φ.term i).IsHermitian)
    (hΦ1 : ∀ i, ‖Φ.term i‖ ≤ 1) (i : Fin N) :
    Real.exp (-β) • (1 : Matrix (V → Fin d) (V → Fin d) ℂ) ≤ localFilter β Φ i := by
  refine le_trans ?_ (((shifted_hermitian Φ (fun j ↦ ‖Φ.term j‖) hΦ i).smul
    (IsSelfAdjoint.all (-β / 2))).exp_mem_Icc_of_norm_le (R := β) ?_).1
  · exact le_rfl
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    have h1 : ‖(shifted Φ (fun j ↦ ‖Φ.term j‖)).term i‖ ≤ 2 := by
      change ‖Φ.term i + ‖Φ.term i‖ • 1‖ ≤ 2
      refine (norm_add_le _ _).trans ?_
      have h2 : ‖‖Φ.term i‖ • (1 : Matrix (V → Fin d) (V → Fin d) ℂ)‖ ≤ 1 := by
        rw [norm_smul, norm_norm]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (IsStarProjection.norm_le _ (.one _))).trans (hΦ1 i)
      linarith [hΦ1 i]
    nlinarith

/-- The filters of Eq. (3) for a Gibbs state, on the system sites of the pairs. -/
def filters (β : ℝ) (Φ : Interaction (fun _ : V ↦ Fin d) S) (hΦ : ∀ i, (Φ.term i).IsHermitian)
    (hc : ∀ i j, Commute (Φ.term i) (Φ.term j)) :
    CommutingFilters (fun _ : (V × Bool) ⊕ Empty ↦ Fin d) (fun i ↦ (S i).map (systemSite V)) where
  term i := placeAlong (X := fun _ ↦ Fin d) (systemSite V) (localFilter β Φ i)
  mem i := placeAlong_mem_supportedOperators_map (X := fun _ ↦ Fin d) _
    (filter_mem (shifted Φ _) β i)
  positive i := by
    have h := filter_posDef (shifted Φ (fun j ↦ ‖Φ.term j‖)) β (shifted_hermitian Φ _ hΦ) i
    exact (posSemidef_placeAlong (X := fun _ ↦ Fin d) _ h.posSemidef).posDef_iff_isUnit.mpr
      (h.isUnit.map (placeAlongHom (X := fun _ : (V × Bool) ⊕ Empty ↦ Fin d) (systemSite V)))
  commute i j := by
    have h := shifted_commute Φ (fun j ↦ ‖Φ.term j‖) hc i j
    exact (((h.smul_left (-β / 2)).smul_right (-β / 2)).exp).map
      (placeAlongHom (X := fun _ : (V × Bool) ⊕ Empty ↦ Fin d) (systemSite V))

variable (hΦ : ∀ i, (Φ.term i).IsHermitian) (hc : ∀ i j, Commute (Φ.term i) (Φ.term j))

/-- For `‖h_λ‖ ≤ 1` the filters satisfy `e^{-β} ≤ Q_λ ≤ 1`. -/
theorem filters_isBounded (hβ : 0 ≤ β) (hΦ1 : ∀ i, ‖Φ.term i‖ ≤ 1) :
    (filters β Φ hΦ hc).IsBounded (Real.exp (-β)) where
  pos := Real.exp_pos _
  le_one i := by
    have h := placeAlong_le_placeAlong (X := fun _ ↦ Fin d) (systemSite V)
      (shifted_filter_le_one Φ hβ hΦ i)
    rw [placeAlong_one] at h
    exact Matrix.le_iff.mp h
  ge i := by
    have h := placeAlong_le_placeAlong (X := fun _ ↦ Fin d) (systemSite V)
      (smul_one_le_localFilter hβ hΦ hΦ1 i)
    rw [← Complex.coe_smul, placeAlong_smul, placeAlong_one] at h
    exact Matrix.le_iff.mp h

/-- The product of the filters is `e^{-β H' / 2}` on the system sites, with the shifted `H'`. -/
theorem filters_product : (filters β Φ hΦ hc).product Finset.univ =
    placeAlong (X := fun _ ↦ Fin d) (systemSite V)
      (localProduct (shifted Φ (fun j ↦ ‖Φ.term j‖)) β (shifted_commute Φ _ hc)) :=
  (Finset.map_noncommProd _ _ _
    (placeAlongHom (X := fun _ : (V × Bool) ⊕ Empty ↦ Fin d) (systemSite V))).symm

variable [NeZero d]

private theorem bellState_pairConfig : ∃ c : ℂ, c ≠ 0 ∧ ∀ a b : V → Fin d,
    bellState V d (pairConfig a b) = if a = b then c else 0 := by
  refine ⟨_, Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr
    (toLp_extend_ne_zero (E := V) (d := d)))), fun a b ↦ ?_⟩
  change _ * (1 * virtualBondProduct (fun _ ↦ d) fun v ↦ (a v, b v)) = _
  by_cases h : a = b
  · subst h; simp [virtualBondProduct, virtualBondBell]
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h, one_mul, virtualBondProduct,
      Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv), mul_zero]

/-- The amplitudes of a filtered product of Bell pairs are the entries of the filter. -/
private theorem filtered_pairConfig (K : Matrix (V → Fin d) (V → Fin d) ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a b : V → Fin d,
      (placeAlong (X := fun _ : (V × Bool) ⊕ Empty ↦ Fin d) (systemSite V) K *ᵥ
        (bellState V d).ofLp) (pairConfig a b) = c * K a b := by
  obtain ⟨c, hc, h⟩ := bellState_pairConfig (V := V) (d := d)
  refine ⟨c, hc, fun a b ↦ ?_⟩
  rw [placeAlong_mulVec_apply_of (X := fun _ : (V × Bool) ⊕ Empty ↦ Fin d) (systemSite V) K _ _
    (fun a' ↦ pairConfig a' b) (fun _ _ ↦ rfl) (fun a' v hv ↦ ?_)]
  · change ∑ a', K a a' * bellState V d (pairConfig a' b) = _
    simp [h, mul_comm]
  · rcases v with ⟨v, _ | _⟩ | v
    · exact absurd rfl (hv v)
    · rfl
    · exact v.elim

/-- The labels of the system sites and those of the ancillas. -/
def pairEquiv : (V → Fin d) × (V → Fin d) ≃ Registers V Empty d where
  toFun p := pairConfig p.1 p.2
  invFun x := (fun v ↦ x (.inl (v, false)), fun v ↦ x (.inl (v, true)))
  left_inv _ := rfl
  right_inv x := by
    funext v
    rcases v with ⟨v, _ | _⟩ | v
    · rfl
    · rfl
    · exact v.elim

/-- The marginal of the normalized vector `(K ⊗ 1) |Bell⟩` on the system sites is
`K Kᴴ / tr (K Kᴴ)`. -/
theorem systemMarginal_normalize (K : Matrix (V → Fin d) (V → Fin d) ℂ) :
    systemMarginal (((‖toEuclideanCLM (𝕜 := ℂ)
        (placeAlong (X := fun _ : (V × Bool) ⊕ Empty ↦ Fin d) (systemSite V) K)
          (bellState V d)‖⁻¹ : ℝ) : ℂ) • toEuclideanCLM (𝕜 := ℂ)
        (placeAlong (X := fun _ : (V × Bool) ⊕ Empty ↦ Fin d) (systemSite V) K)
          (bellState V d)) = (K * Kᴴ).trace⁻¹ • (K * Kᴴ) := by
  obtain ⟨c, hc0, h⟩ := filtered_pairConfig (V := V) K
  set y := toEuclideanCLM (𝕜 := ℂ) (placeAlong (X := fun _ : (V × Bool) ⊕ Empty ↦ Fin d)
    (systemSite V) K) (bellState V d) with hy
  have hya : ∀ a b, y (pairConfig a b) = c * K a b := h
  have hm : ∀ a a', ∑ b, y (pairConfig a b) * star (y (pairConfig a' b)) =
      (c * star c) * (K * Kᴴ) a a' := fun a a' ↦ by
    simp only [hya, Matrix.mul_apply, conjTranspose_apply, star_mul', Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have htr : ((‖y‖ ^ 2 : ℝ) : ℂ) = (c * star c) * (K * Kᴴ).trace := by
    rw [EuclideanSpace.norm_sq_eq, ← pairEquiv.sum_comp, Fintype.sum_prod_type, trace,
      Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [diag_apply, ← hm, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl
  have hcc : c * star c ≠ 0 := mul_ne_zero hc0 (star_ne_zero.mpr hc0)
  ext a a'
  change ∑ b, (((‖y‖⁻¹ : ℝ) : ℂ) * y (pairConfig a b)) *
    star (((‖y‖⁻¹ : ℝ) : ℂ) * y (pairConfig a' b)) = (K * Kᴴ).trace⁻¹ * (K * Kᴴ) a a'
  have h1 : ∀ b, (((‖y‖⁻¹ : ℝ) : ℂ) * y (pairConfig a b)) *
      star (((‖y‖⁻¹ : ℝ) : ℂ) * y (pairConfig a' b)) =
      (((‖y‖ ^ 2 : ℝ) : ℂ))⁻¹ * (y (pairConfig a b) * star (y (pairConfig a' b))) := fun b ↦ by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  simp only [h1]
  rw [← Finset.mul_sum, hm, htr, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hcc]

/-- **Eq. (4) of arXiv:1508.00570v2 for the prepared state.** The marginal of the normalized
filtered state on the system sites is the Gibbs state of `H = ∑ h_λ`. -/
theorem systemMarginal_filteredState :
    systemMarginal ((filters β Φ hΦ hc).filteredState (bellState V d)) =
      density β Φ.hamiltonian := by
  set K := localProduct (shifted Φ (fun j ↦ ‖Φ.term j‖)) β (shifted_commute Φ _ hc) with hK
  have hKK : K * Kᴴ = exp ((-β) • (shifted Φ (fun j ↦ ‖Φ.term j‖)).hamiltonian) := by
    rw [hK, localProduct_eq, ← marginal,
      thermal_marginal β (Interaction.isHermitian_hamiltonian (shifted_hermitian Φ _ hΦ))]
  rw [← density_shift_terms Φ β (fun j ↦ ‖Φ.term j‖), density, ← hKK]
  refine Eq.trans ?_ (systemMarginal_normalize K)
  rw [← filters_product hΦ hc]
  rfl

end Filters

/-- **Gate count for Gibbs states**, Eqs. (1), (4) of arXiv:1508.00570v2. A purification of
`e^{-β H} / tr e^{-β H}`, `H = ∑ h_λ` with `N` commuting terms of norm at most `1`, is prepared
within the error `ε` by `O(N polylog(N/ε))` gates if the parent Hamiltonians of the first `n`
filters have the gap `δ` for `1 ≤ n < N`. -/
theorem exists_preparation_gateCount {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (κ D : ℕ) {d : ℕ}
    [NeZero d] : ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} {S : Fin N → Finset V} (_ : 1 ≤ N)
      (G : SimpleGraph ((V × Bool) ⊕ Empty))
      (_ : BoundedGeometry G (fun i ↦ (S i).map (systemSite V)) (pair Empty) κ)
      (_ : PolynomialGeometry G (fun i ↦ (S i).map (systemSite V)) κ D)
      (Φ : Interaction (fun _ : V ↦ Fin d) S) (hΦ : ∀ i, (Φ.term i).IsHermitian)
      (_ : ∀ i, ‖Φ.term i‖ ≤ 1) (hc : ∀ i j, Commute (Φ.term i) (Φ.term j))
      (_ : ∀ n, 1 ≤ n → n < N → IsGapped (((filters β Φ hΦ hc).interpolate
        (prefixStage N n)).parent (constraints V Empty d)).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1),
      ∃ φ, systemMarginal φ = density β Φ.hamiltonian ∧
        IsPreparedWithin (bellState V d) φ ε
          (C * N * (1 + Real.log (N / ε)) ^ k) (C * N * (1 + Real.log (N / ε)) ^ k)
          (C * N * (1 + Real.log (N / ε)) ^ k) := by
  obtain ⟨C, k, hC, h⟩ := exists_bell_preparation_gateCount (Real.exp_pos (-β))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ)) hδ κ D (d := d)
  refine ⟨C, k, hC, ?_⟩
  intro V _ _ N S hN G hG hG' Φ hΦ hΦ1 hc hgap ε hε hε1
  exact ⟨_, systemMarginal_filteredState hΦ hc,
    h hN G hG hG' _ (filters_isBounded hΦ hc hβ hΦ1) hgap ε hε hε1⟩

/-- **Gate count and depth for Gibbs states**, Eqs. (1), (2), (4) of arXiv:1508.00570v2: depth
`O(polylog(N/ε))` if the parent Hamiltonians of all nonempty sets of filters have the gap `δ`. -/
theorem exists_preparation_depth {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (κ D : ℕ) {d : ℕ}
    [NeZero d] : ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} {S : Fin N → Finset V} (_ : 1 ≤ N)
      (G : SimpleGraph ((V × Bool) ⊕ Empty))
      (_ : BoundedGeometry G (fun i ↦ (S i).map (systemSite V)) (pair Empty) κ)
      (_ : PolynomialGeometry G (fun i ↦ (S i).map (systemSite V)) κ D)
      (Φ : Interaction (fun _ : V ↦ Fin d) S) (hΦ : ∀ i, (Φ.term i).IsHermitian)
      (_ : ∀ i, ‖Φ.term i‖ ≤ 1) (hc : ∀ i j, Commute (Φ.term i) (Φ.term j))
      (_ : ∀ s : Finset (Fin N), s.Nonempty → IsGapped (((filters β Φ hΦ hc).interpolate
        (onFilters s)).parent (constraints V Empty d)).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1),
      ∃ φ, systemMarginal φ = density β Φ.hamiltonian ∧
        IsPreparedWithin (bellState V d) φ ε
          (C * N * (1 + Real.log (N / ε)) ^ k) (C * (1 + Real.log (N / ε)) ^ k)
          (C * N * (1 + Real.log (N / ε)) ^ k) := by
  obtain ⟨C, k, hC, h⟩ := exists_bell_preparation_depth (Real.exp_pos (-β))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ)) hδ κ D (d := d)
  refine ⟨C, k, hC, ?_⟩
  intro V _ _ N S hN G hG hG' Φ hΦ hΦ1 hc hgap ε hε hε1
  exact ⟨_, systemMarginal_filteredState hΦ hc,
    h hN G hG hG' _ (filters_isBounded hΦ hc hβ hΦ1) hgap ε hε hε1⟩

end TNLean.PEPS.Gibbs
