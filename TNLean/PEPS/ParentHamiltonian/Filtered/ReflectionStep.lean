/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.StageRegion
public import QICLean.Analysis.Projection.PosSemidefSupport
public import QICLean.Circuit.Protocol.GroundStateReflection
import QICLean.Algebra.Combinatorics.ConnectedSetCount
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Switching filters by phase reflections

The setting is that of Ge, Molnár and Cirac, arXiv:1508.00570v2, Eqs. (3)–(9): commuting filters
`Q_1, …, Q_N` act on the ground state `Ω` of a sum of local constraints, and are switched on one
after the other. The construction here is not the one of the source. Instead of an adiabatic
evolution, the state with some values of the filters is taken to the state with other values by two
phase reflections. This is possible without error if the overlap of the two states is at least
`1/2`. Each reflection is performed by a quantum walk built from sweeps through the projections onto
the kernels of the local parent terms. For a gap `g` it needs a number of sweeps proportional to
`1/√g`, and only the terms in the light cone of the changed filters.

## Main results

* `CommutingFilters.IsSwitch` — a change of the filters inside a region by steps with overlaps at
  least `1/2`.
* `CommutingFilters.isSwitch_update` — one filter.
* `CommutingFilters.exists_switch_circuit` — the circuit for a switch.
-/

@[expose] public section

open Matrix ManyBody QuantumCircuit
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace TNLean.PEPS.CommutingFilters

/-- Two vectors at a relative distance at most `1/3` have an overlap at least `1/2`. -/
private theorem half_le_overlap {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {z z' : F} (hz : z ≠ 0) (h : ‖z' - z‖ ≤ ‖z‖ / 3) :
    1 / 2 ≤ ‖⟪((‖z'‖⁻¹ : ℝ) : ℂ) • z', ((‖z‖⁻¹ : ℝ) : ℂ) • z⟫_ℂ‖ := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : ‖z'‖ ≤ 4 / 3 * ‖z‖ := by
    have := norm_add_le (z' - z) z
    rw [sub_add_cancel] at this; linarith
  have h2 : 2 / 3 * ‖z‖ ^ 2 ≤ ‖⟪z', z⟫_ℂ‖ := by
    have e : ⟪z, z⟫_ℂ = ⟪z', z⟫_ℂ - ⟪z' - z, z⟫_ℂ := by rw [inner_sub_left]; ring
    have h3 : ‖⟪z, z⟫_ℂ‖ = ‖z‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    have h4 := norm_sub_le ⟪z', z⟫_ℂ ⟪z' - z, z⟫_ℂ
    rw [← e, h3] at h4
    have h5 := (norm_inner_le_norm (𝕜 := ℂ) (z' - z) z).trans
      (mul_le_mul_of_nonneg_right h hz0.le)
    nlinarith
  have hz' : 0 < ‖z'‖ := by
    have := norm_sub_norm_le z (z - z')
    rw [sub_sub_cancel, norm_sub_rev] at this; linarith
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
    Complex.norm_real, norm_inv, norm_inv, norm_norm, norm_norm, ← mul_assoc, ← mul_inv,
    inv_mul_eq_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- A unitary matrix does not increase the norm. -/
private theorem norm_unitary_apply_le {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (x : EuclideanSpace ℂ n) :
    ‖toEuclideanCLM (𝕜 := ℂ) U x‖ ≤ ‖x‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [l2_opNorm_toEuclideanCLM]
  cases isEmpty_or_nonempty n
  · rw [Subsingleton.elim U 0, norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary hU).le

section Geometry

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V} {G : SimpleGraph V} {κ : ℕ}

open scoped Classical in
/-- The constraints at graph distance less than `ρ` from the set of sites `Z`. For the support of
one filter these are the terms in Eq. (7) of arXiv:1508.00570v2. -/
def nearTerms (G : SimpleGraph V) (T : E → Finset V) (Z : Finset V) (ρ : ℝ) : Finset E :=
  Finset.univ.filter fun e ↦ ∃ x ∈ T e, ∃ y ∈ Z, ∃ k : ℕ, G.edist x y ≤ k ∧ (k : ℝ) < ρ

/-- The support of the parent terms at graph distance less than `ρ` from `Z`. -/
def nearRegion (G : SimpleGraph V) (S : Fin N → Finset V) (T : E → Finset V) (Z : Finset V)
    (ρ : ℝ) : Finset V :=
  (nearTerms G T Z ρ).biUnion fun e ↦ region S (T e)

omit [Fintype V] [DecidableEq V] in
theorem mem_nearTerms_of_not_disjoint {Z : Finset V} {e : E} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ¬ Disjoint Z (T e)) : e ∈ nearTerms G T Z ρ := by
  obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp h
  simp only [nearTerms, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x, hx', x, hx, 0, by simp, by simpa using hρ⟩

omit [Fintype V] in
/-- The constraints near a set, enlarged by one range of the interaction. -/
theorem disjoint_region_of_notMem_nearTerms (hG : BoundedGeometry G S T κ) (Z : Finset V) (j : ℕ)
    {e f : E} (he : e ∉ nearTerms G T Z (1 + 2 * κ * (j + 1 : ℕ)))
    (hf : f ∈ nearTerms G T Z (1 + 2 * κ * j)) :
    Disjoint (region S (T e)) (region S (T f)) := by
  by_contra hne
  obtain ⟨w, hwe, hwf⟩ := Finset.not_disjoint_iff.mp hne
  obtain ⟨i, hi⟩ := hG.touching_nonempty e
  obtain ⟨xe, -, hxe⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
  refine he ?_
  simp only [nearTerms, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
  obtain ⟨xf, hxf, y, hy, k, hk, hkρ⟩ := hf
  refine ⟨xe, hxe, y, hy, κ + (κ + k), ?_, ?_⟩
  · push_cast
    refine (G.edist_triangle (v := w)).trans (add_le_add
      (hG.diam_region e xe (Finset.mem_union_left _ hxe) w hwe) ?_)
    exact (G.edist_triangle (v := xf)).trans (add_le_add
      (hG.diam_region f w hwf xf (Finset.mem_union_left _ hxf)) hk)
  · push_cast at hkρ ⊢; linarith

omit [Fintype V] [DecidableEq V] in
theorem nearTerms_mono (Z : Finset V) {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    nearTerms G T Z ρ ⊆ nearTerms G T Z ρ' := by
  intro e he
  simp only [nearTerms, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  obtain ⟨x, hx, y, hy, k, hk, hkρ⟩ := he
  exact ⟨x, hx, y, hy, k, hk, hkρ.trans_le h⟩

omit [Fintype V] in
/-- The number of parent terms overlapping with a given one. -/
theorem card_overlapping_le (hG : BoundedGeometry G S T κ) (e : E) :
    (Finset.univ.filter fun f ↦ ¬ Disjoint (region S (T e)) (region S (T f))).card ≤ κ * κ := by
  classical
  have h : (Finset.univ.filter fun f ↦ ¬ Disjoint (region S (T e)) (region S (T f))) ⊆
      (region S (T e)).biUnion fun x ↦ Finset.univ.filter fun f ↦ x ∈ region S (T f) := by
    intro f hf
    obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hf).2
    exact Finset.mem_biUnion.mpr ⟨x, hx, by simpa using hx'⟩
  exact (Finset.card_le_card h).trans ((Finset.card_biUnion_le_card_mul _ _ κ
    fun x _ ↦ hG.card_site x).trans (Nat.mul_le_mul_right _ (hG.card_region e)))

omit [Fintype V] in
/-- The parent terms in a bounded number of classes with disjoint supports. -/
theorem exists_termColoring (hG : BoundedGeometry G S T κ) : ∃ col : E → ℕ,
    (∀ e, col e < κ * κ + 1) ∧
      ∀ e f, e ≠ f → col e = col f → Disjoint (region S (T e)) (region S (T f)) := by
  classical
  let Γ : SimpleGraph E :=
    { Adj := fun e f ↦ e ≠ f ∧ ¬ Disjoint (region S (T e)) (region S (T f))
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 h'.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  obtain ⟨c⟩ : Γ.Colorable (κ * κ + 1) := by
    refine SimpleGraph.colorable_succ_of_forall_degree_le _ fun e ↦ ?_
    refine (Finset.card_le_card fun f hf ↦ ?_).trans (card_overlapping_le hG e)
    rw [SimpleGraph.mem_neighborFinset] at hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2⟩
  let c' : E → Fin (κ * κ + 1) := c
  refine ⟨fun e ↦ c' e, fun e ↦ (c' e).isLt, fun e f hef h ↦ ?_⟩
  by_contra hd
  exact c.valid (v := e) (w := f) ⟨hef, hd⟩ (Fin.ext h)

end Geometry

section Support

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The support projection of a positive matrix of norm at most `τ` bounds its quadratic form. -/
private theorem re_inner_le_supportProj {A : Matrix n n ℂ} (hA : A.PosSemidef) {τ : ℝ}
    (hτ : ‖A‖ ≤ τ) (x : EuclideanSpace ℂ n) :
    (⟪x, toEuclideanCLM (𝕜 := ℂ) A x⟫_ℂ).re ≤
      τ * (⟪x, toEuclideanCLM (𝕜 := ℂ) hA.isHermitian.supportProj x⟫_ℂ).re := by
  set p := hA.isHermitian.supportProj
  have hp : p.IsHermitian := hA.isHermitian.supportProj_isHermitian
  have hpp : p * p = p := hA.isHermitian.supportProj_idem
  have hsym : ∀ y z : EuclideanSpace ℂ n, ⟪toEuclideanCLM (𝕜 := ℂ) p y, z⟫_ℂ =
      ⟪y, toEuclideanCLM (𝕜 := ℂ) p z⟫_ℂ := isSymmetric_toEuclideanLin_iff.mpr hp
  set y := toEuclideanCLM (𝕜 := ℂ) p x with hy
  have h1 : toEuclideanCLM (𝕜 := ℂ) A x =
      toEuclideanCLM (𝕜 := ℂ) p (toEuclideanCLM (𝕜 := ℂ) A y) := by
    rw [hy, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
      mul_assoc, hA.isHermitian.mul_supportProj_self, hA.isHermitian.supportProj_mul_self]
  have h2 : ⟪x, y⟫_ℂ = ⟪y, y⟫_ℂ := by
    rw [hy, hsym, ← mul_apply_eq_comp, ← map_mul, hpp]
  have h3 : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h1, ← hsym, ← hy, h2, h3]
  calc (⟪y, toEuclideanCLM (𝕜 := ℂ) A y⟫_ℂ).re ≤ ‖⟪y, toEuclideanCLM (𝕜 := ℂ) A y⟫_ℂ‖ :=
        Complex.re_le_norm _
    _ ≤ ‖y‖ * (τ * ‖y‖) := by
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (norm_nonneg _))
        rw [l2_opNorm_toEuclideanCLM]; gcongr
    _ = _ := by ring

private theorem supportProj_apply_eq_zero {A : Matrix n n ℂ} (hA : A.PosSemidef)
    {x : EuclideanSpace ℂ n} (h : toEuclideanCLM (𝕜 := ℂ) A x = 0) :
    toEuclideanCLM (𝕜 := ℂ) hA.isHermitian.supportProj x = 0 :=
  congrArg (WithLp.toLp 2)
    (hA.supportProj_mulVec_eq_zero_of_mulVec_eq_zero _ (congrArg WithLp.ofLp h))

end Support

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V}

/-- The normalized filtered state with the parameters `u`. -/
def stateAt (Q : CommutingFilters X S) (Ω : EuclideanSpace ℂ (Config X))
    (u : Fin N → unitInterval) : EuclideanSpace ℂ (Config X) :=
  (Q.interpolate u).filteredState Ω

theorem norm_stateAt (Q : CommutingFilters X S) {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0)
    (u : Fin N → unitInterval) : ‖stateAt Q Ω u‖ = 1 := filteredState_norm _ hΩ

/-- Nearby values of one filter give states with an overlap at least `1/2`. -/
theorem half_le_overlap_update {Q : CommutingFilters X S} {q₀ : ℝ} (hQ : Q.IsBounded q₀)
    (hq : q₀ ≤ 1) {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0) (u : Fin N → unitInterval)
    (n : Fin N) {t t' : unitInterval} (h : |(t' : ℝ) - t| ≤ q₀ / 3) :
    1 / 2 ≤ ‖⟪stateAt Q Ω (Function.update u n t'), stateAt Q Ω (Function.update u n t)⟫_ℂ‖ := by
  classical
  have hq0 := hQ.pos
  set y := toEuclideanCLM (𝕜 := ℂ)
    ((Q.interpolate (Function.update u n 0)).product (Finset.univ.erase n)) Ω with hy
  have hz : ∀ t : unitInterval, toEuclideanCLM (𝕜 := ℂ)
      ((Q.interpolate (Function.update u n t)).product Finset.univ) Ω =
        toEuclideanCLM (𝕜 := ℂ) (Q.interpolateTerm n t) y := fun t ↦ by
    have h1 : (Q.interpolate (Function.update u n t)).term n = Q.interpolateTerm n t := by
      change Q.interpolateTerm n (Function.update u n t n) = _
      rw [Function.update_self]
    have h2 : (Q.interpolate (Function.update u n t)).product (Finset.univ.erase n) =
        (Q.interpolate (Function.update u n 0)).product (Finset.univ.erase n) :=
      product_congr fun i hi ↦ by
        change Q.interpolateTerm i (Function.update u n t i) =
          Q.interpolateTerm i (Function.update u n 0 i)
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
          Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have h3 : (Q.interpolate (Function.update u n t)).product Finset.univ =
        (Q.interpolate (Function.update u n t)).term n *
          (Q.interpolate (Function.update u n t)).product (Finset.univ.erase n) :=
      (Finset.mul_noncommProd_erase _ (Finset.mem_univ n) _ _).symm
    rw [h3, h1, h2, map_mul, mul_apply_eq_comp]
  have hz0 : toEuclideanCLM (𝕜 := ℂ) (Q.interpolateTerm n t) y ≠ 0 := by
    intro h0
    have h1 := (Q.interpolate (Function.update u n t)).filteredState_norm hΩ
    simp only [filteredState, hz, h0, norm_zero, smul_zero] at h1
    exact zero_ne_one h1
  have hy1 : ‖y‖ ≤ q₀⁻¹ * ‖toEuclideanCLM (𝕜 := ℂ) (Q.interpolateTerm n t) y‖ := by
    have h1 := (hQ.interpolate hq fun _ ↦ t).norm_inv_term_le n
    have h2 : toEuclideanCLM (𝕜 := ℂ) (Q.interpolateTerm n t)⁻¹
        (toEuclideanCLM (𝕜 := ℂ) (Q.interpolateTerm n t) y) = y := by
      rw [← mul_apply_eq_comp, ← map_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
        (Q.interpolateTerm_posDef n t).isUnit), map_one, one_apply_eq_self]
    conv_lhs => rw [← h2]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [l2_opNorm_toEuclideanCLM]
    gcongr
    exact h1
  have hQ1 : ‖1 - Q.term n‖ ≤ 1 := by
    refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ (nonneg_iff_posSemidef.mpr
      (hQ.le_one n))).mpr ?_
    rw [Matrix.le_iff, sub_sub_cancel]
    exact (Q.positive n).posSemidef
  rw [stateAt, stateAt, filteredState, filteredState, hz t, hz t']
  refine half_le_overlap hz0 ?_
  have h1 : toEuclideanCLM (𝕜 := ℂ) (Q.interpolateTerm n t') y -
      toEuclideanCLM (𝕜 := ℂ) (Q.interpolateTerm n t) y =
        ((t - t' : ℝ) : ℂ) • toEuclideanCLM (𝕜 := ℂ) (1 - Q.term n) y := by
    rw [← _root_.sub_apply, ← map_sub, ← _root_.smul_apply, ← map_smul]
    congr 2
    rw [interpolateTerm, interpolateTerm]
    push_cast
    module
  rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  calc |(t' : ℝ) - t| * ‖toEuclideanCLM (𝕜 := ℂ) (1 - Q.term n) y‖
      ≤ q₀ / 3 * (1 * (q₀⁻¹ * ‖toEuclideanCLM (𝕜 := ℂ) (Q.interpolateTerm n t) y‖)) := by
        gcongr
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [l2_opNorm_toEuclideanCLM]
        gcongr
    _ = _ := by field_simp

/-! ### Switching a block of filters -/

/-- **A switch of filters inside `Z`.** The parameters `u` and `u'` are joined by `J` steps which
change only filters with support in `Z`. All parent Hamiltonians on the way have the gap `g` above
the filtered state, and consecutive filtered states have an overlap at least `1/2`. -/
def IsSwitch (Q : CommutingFilters X S) (P : Interaction X T) (Ω : EuclideanSpace ℂ (Config X))
    (g : ℝ) (J : ℕ) (Z : Finset V) (u u' : Fin N → unitInterval) : Prop :=
  ∃ w : ℕ → Fin N → unitInterval, w 0 = u ∧ w J = u' ∧ (∀ j i, ¬ S i ⊆ Z → w j i = u i) ∧
    (∀ j ≤ J, ∀ y : EuclideanSpace ℂ (Config X), ⟪stateAt Q Ω (w j), y⟫_ℂ = 0 →
      g * ‖y‖ ^ 2 ≤ (⟪y, toEuclideanCLM (𝕜 := ℂ)
        ((Q.interpolate (w j)).parent P).hamiltonian y⟫_ℂ).re) ∧
    ∀ j < J, 1 / 2 ≤ ‖⟪stateAt Q Ω (w (j + 1)), stateAt Q Ω (w j)⟫_ℂ‖

/-- **One filter.** If the parent Hamiltonian with the filter `n` off has the gap `δ`, the filter
`n` is switched on in a number `J ≥ 3/q₀` of steps with the gap `q₀² δ`. -/
theorem isSwitch_update {Q : CommutingFilters X S} {q₀ : ℝ} (hQ : Q.IsBounded q₀)
    (hq : q₀ ≤ 1) {P : Interaction X T} (hP : ∀ e, (P.term e).PosSemidef)
    {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) {δ : ℝ} (hδ : 0 ≤ δ)
    {u : Fin N → unitInterval} {n : Fin N} (hu : u n = 0)
    (hgap : IsGapped ((Q.interpolate u).parent P).hamiltonian 0 δ) {J : ℕ} (hJ : 3 / q₀ ≤ J) :
    IsSwitch Q P Ω (q₀ ^ 2 * δ) J (S n) u (Function.update u n 1) := by
  have hq0 := hQ.pos
  have hJ0 : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJ
  have hu0 : Function.update u n 0 = u := Function.update_eq_self_iff.mpr hu.symm
  let t : ℕ → unitInterval := fun j ↦ Set.projIcc 0 1 zero_le_one (j / J)
  have ht : ∀ j ≤ J, (t j : ℝ) = j / J := fun j hj ↦ by
    have : (j : ℝ) / J ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hJ0).mpr (by exact_mod_cast hj)⟩
    simp only [t, Set.projIcc_of_mem _ this]
  have ht0 : t 0 = 0 := by simp [t]
  have htJ : t J = 1 := Subtype.ext (by rw [ht J le_rfl, div_self hJ0.ne']; rfl)
  refine ⟨fun j ↦ Function.update u n (t j), by simp only [ht0, hu0], by simp only [htJ],
    fun j i hi ↦ Function.update_of_ne (fun h ↦ hi (by rw [h])) _ _,
    fun j _ y hy ↦ ?_, fun j hj ↦ ?_⟩
  · rw [← hu0] at hgap
    obtain ⟨w, -, hw0, hgap'⟩ := quadratic_gap_interpolate hQ hq P hP u n hδ
      (filteredState_norm (Q.interpolate (Function.update u n 0)) hΩ)
      ((parent_apply_eq_zero_iff hP hker hΩ _).mpr ⟨1, (one_smul _ _).symm⟩)
      (fun y hy ↦ quadratic_gap_of_isGapped hP hker hΩ hgap hy) (t j)
    refine hgap' y ?_
    obtain ⟨c, hc⟩ := (parent_apply_eq_zero_iff hP hker hΩ w).mp hw0
    rw [hc, inner_smul_left]
    exact mul_eq_zero_of_right _ hy
  · refine half_le_overlap_update hQ hq hΩ u n ?_
    rw [ht _ hj, ht _ hj.le, ← sub_div, Nat.cast_succ, add_sub_cancel_left,
      abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ hq0] at hJ
    rw [div_le_div_iff₀ hJ0 (by norm_num)]; linarith

set_option linter.unusedFintypeInType false in
/-- Every parent term annihilates the state. -/
theorem parent_term_stateAt (Q : CommutingFilters X S) {P : Interaction X T}
    (hP : ∀ e, (P.term e).PosSemidef) {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) (u : Fin N → unitInterval)
    (e : E) : toEuclideanCLM (𝕜 := ℂ) (((Q.interpolate u).parent P).term e)
      (stateAt Q Ω u) = 0 := by
  have h := (parent_apply_eq_zero_iff (Q := Q.interpolate u) hP hker hΩ _).mpr
    ⟨1, (one_smul _ _).symm⟩
  exact congrArg (WithLp.toLp 2) ((Interaction.hamiltonian_mulVec_eq_zero_iff
    (parent_positive _ P hP)).mp (congrArg WithLp.ofLp h) e)

omit [Fintype E] in
theorem dressing_congr (Q : CommutingFilters X S) {u u' : Fin N → unitInterval} {Y : Finset V}
    (h : ∀ i, ¬ Disjoint (S i) Y → u i = u' i) :
    (Q.interpolate u).dressing Y = (Q.interpolate u').dressing Y := by
  rw [dressing, dressing, product_congr fun i hi ↦ ?_]
  change Q.interpolateTerm i (u i) = Q.interpolateTerm i (u' i)
  rw [h i (Finset.mem_filter.mp hi).2]

omit [Fintype E] in
/-- A parent term depends only on the filters that meet the constraint. -/
theorem parent_term_congr (Q : CommutingFilters X S) (P : Interaction X T)
    {u u' : Fin N → unitInterval} {e : E} (h : ∀ i, ¬ Disjoint (S i) (T e) → u i = u' i) :
    ((Q.interpolate u).parent P).term e = ((Q.interpolate u').parent P).term e := by
  change (Q.interpolate u).dressing (T e) * P.term e * (Q.interpolate u).dressing (T e) = _
  rw [Q.dressing_congr h]
  rfl

/-! ### The number of sweeps -/

/-- The two methods for a phase reflection about a ground state by `s` sweeps through the local
projections: all sweeps in one coherent measurement, or a quantum walk with `s` steps of two sweeps
each. For a gap `g` the first needs a number of sweeps proportional to `1/g` and one test of the
measurement results. The second needs a number proportional to `1/√g` and a test in each step. -/
inductive ReflectionMethod
  | direct
  | walk

/-- The contraction factor of one sweep in quadratic form, for the gap `g`. -/
def sweepContraction (q₀ g : ℝ) (κ : ℕ) : ℝ :=
  (1 + g / (q₀⁻¹ ^ κ) ^ 2 / (((κ * κ : ℕ) : ℝ) + 1) ^ 2)⁻¹

/-- The powers `2^0, …, 2^(m-1)` of the walk are averaged, with `m = walkExponent`, so that `2^m`
is of the order of the inverse square root of the gap. -/
def walkExponent (q₀ g : ℝ) (κ : ℕ) : ℕ := Nat.clog 2 ⌈2 / √(1 - sweepContraction q₀ g κ)⌉₊

/-- The factor by which the error decreases with each sweep, or each step of the walk. -/
def sweepFactor : ReflectionMethod → ℝ → ℝ → ℕ → ℝ
  | .direct, q₀, g, κ => sweepContraction q₀ g κ
  | .walk, q₀, g, κ => Real.exp (-(Real.log 2 / 2 ^ walkExponent q₀ g κ))

theorem sweepContraction_pos {q₀ g : ℝ} (hg : 0 ≤ g) (κ : ℕ) : 0 < sweepContraction q₀ g κ := by
  exact inv_pos.mpr (by positivity)

theorem sweepContraction_lt_one {q₀ g : ℝ} (hq0 : 0 < q₀) (hg : 0 < g) (κ : ℕ) :
    sweepContraction q₀ g κ < 1 :=
  inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (by positivity))

theorem sweepFactor_nonneg (m : ReflectionMethod) (q₀ : ℝ) {g : ℝ} (hg : 0 ≤ g) (κ : ℕ) :
    0 ≤ sweepFactor m q₀ g κ := by
  cases m
  · exact (sweepContraction_pos hg κ).le
  · exact (Real.exp_pos _).le

private theorem one_le_walkExponent {q₀ g : ℝ} (hq0 : 0 < q₀) (hg : 0 < g) (κ : ℕ) :
    1 ≤ (2 : ℝ) ^ walkExponent q₀ g κ * (1 / 2 * √(1 - sweepContraction q₀ g κ)) := by
  have h0 := Real.sqrt_pos.mpr (sub_pos.mpr (sweepContraction_lt_one hq0 hg κ))
  have h1 : 2 / √(1 - sweepContraction q₀ g κ) ≤ 2 ^ walkExponent q₀ g κ :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two _)
  calc (1 : ℝ) = 2 / √(1 - sweepContraction q₀ g κ) *
        (1 / 2 * √(1 - sweepContraction q₀ g κ)) := by field_simp
    _ ≤ _ := by gcongr

private theorem half_pow_le (q₀ g : ℝ) (κ s : ℕ) :
    (1 / 2 : ℝ) ^ (s / 2 ^ walkExponent q₀ g κ) ≤ 2 * sweepFactor .walk q₀ g κ ^ s := by
  set m := walkExponent q₀ g κ
  have h1 : ((s : ℝ) / 2 ^ m) - 1 ≤ (s / 2 ^ m : ℕ) := by
    have h2 := Nat.lt_div_mul_add (a := s) (b := 2 ^ m) (by positivity)
    have h3 : (s : ℝ) < (s / 2 ^ m : ℕ) * 2 ^ m + 2 ^ m := by exact_mod_cast h2
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc (1 / 2 : ℝ) ^ (s / 2 ^ m) = Real.exp (-(Real.log 2 * (s / 2 ^ m : ℕ))) := by
        rw [mul_comm, ← mul_neg, Real.exp_natCast_mul, Real.exp_neg,
          Real.exp_log two_pos, one_div]
    _ ≤ Real.exp (Real.log 2 + s * -(Real.log 2 / 2 ^ m)) := by
        refine Real.exp_le_exp.mpr ?_
        have h4 := mul_le_mul_of_nonneg_left h1 hl.le
        have e : Real.log 2 * (s / 2 ^ m - 1) = s * (Real.log 2 / 2 ^ m) - Real.log 2 := by ring
        rw [e] at h4
        linarith
    _ = _ := by rw [Real.exp_add, Real.exp_log two_pos, Real.exp_natCast_mul]; rfl

/-- The number of two-site gates for one projection. -/
def letterCost (d κ : ℕ) : ℕ := 24576 * (2 * d) ^ (2 * κ)

/-- The radius of the light cone of `s` steps of the walk. -/
def sweepRadius (κ s : ℕ) : ℕ := 1 + 2 * κ * (2 * s * (κ * κ + 1))

/-- The depth of one phase reflection with `s` sweeps and registers of at most `2^k` qubits. -/
def reflectionDepth : ReflectionMethod → ℕ → ℕ → ℕ → ℕ → ℕ
  | .direct, d, κ, s, k => 10 * (s * (κ * κ + 1) + k + 1) * letterCost d κ
  | .walk, d, κ, s, k => 10 * s * (κ * κ + 1 + k + 1) * letterCost d κ

/-- The number of gates of one phase reflection with `s` sweeps through `M` projections. -/
def reflectionGates (d κ s M : ℕ) : ℕ := 30 * s * M * letterCost d κ

/-- The size of the register that is tested in one phase reflection. -/
def registerSize : ReflectionMethod → ℕ → ℕ → ℕ
  | .direct, s, M => s * M + 1
  | .walk, s, M => M + s

private theorem exists_registers {A : Type*} [DecidableEq A] {W : Finset A} {a b c : ℕ}
    (h : a + b + c ≤ W.card) : ∃ C B W' : Finset A, C ∪ B ∪ W' ⊆ W ∧ Disjoint C B ∧
      Disjoint C W' ∧ Disjoint B W' ∧ C.card = a ∧ B.card = b ∧ W'.card = c := by
  obtain ⟨C, hC, hCa⟩ := Finset.exists_subset_card_eq (show a ≤ W.card by omega)
  have h1 : (W \ C).card = W.card - a := by rw [Finset.card_sdiff_of_subset hC, hCa]
  obtain ⟨B, hB, hBb⟩ := Finset.exists_subset_card_eq (show b ≤ (W \ C).card by omega)
  have h2 : ((W \ C) \ B).card = W.card - a - b := by
    rw [Finset.card_sdiff_of_subset hB, hBb, h1]
  obtain ⟨W', hW', hWc⟩ := Finset.exists_subset_card_eq (show c ≤ ((W \ C) \ B).card by omega)
  refine ⟨C, B, W', Finset.union_subset (Finset.union_subset hC (hB.trans Finset.sdiff_subset))
    ((hW'.trans Finset.sdiff_subset).trans Finset.sdiff_subset), ?_, ?_, ?_, hCa, hBb, hWc⟩
  · exact (Finset.disjoint_sdiff).mono_right hB
  · exact (Finset.disjoint_sdiff).mono_right (hW'.trans Finset.sdiff_subset)
  · exact (Finset.disjoint_sdiff).mono_right hW'

/-- The phase reflection about the state with the parameters `u`, with an arbitrary number `t` of
sweeps for one step of the walk and an arbitrary polynomial. -/
private theorem exists_reflection_of_polynomial {Q : CommutingFilters X S} {q₀ : ℝ}
    (hQ : Q.IsBounded q₀) (hq : q₀ ≤ 1) {G : SimpleGraph V} {κ d : ℕ}
    (hG : BoundedGeometry G S T κ) (hd : 1 ≤ d)
    (hX : ∀ v, Fintype.card (X v) ≤ d) {P : Interaction X T} (hP : ∀ e, (P.term e).PosSemidef)
    (hP1 : ∀ e, ‖P.term e‖ ≤ 1) {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) {g : ℝ} (hg : 0 < g)
    {u : Fin N → unitInterval} (hgap : ∀ y : EuclideanSpace ℂ (Config X),
      ⟪stateAt Q Ω u, y⟫_ℂ = 0 → g * ‖y‖ ^ 2 ≤ (⟪y, toEuclideanCLM (𝕜 := ℂ)
        ((Q.interpolate u).parent P).hamiltonian y⟫_ℂ).re)
    (Z : Finset V) {t s n : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) (hn : s * t = n) {l' : List ℕ}
    (hl' : ∀ n ∈ l', 1 ≤ n) (hls : l'.sum ≤ s) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ x, 0 ≤ x → x ≤ sweepContraction q₀ g κ ^ t →
      |(walkPoly (averagePoly l')).eval x| ≤ η) {M k : ℕ} (hM1 : 1 ≤ M)
    (hk : t * M + l'.length ≤ 2 ^ k) (hM : (nearTerms G T Z (sweepRadius κ n)).card ≤ M)
    {A : Type} [Fintype A] [DecidableEq A] {W : Finset A}
    (hW : 2 * (t * M + l'.length) ≤ W.card)
    {b : ℂ} (hb : ‖1 - b‖ = 1) :
    ∃ U, IsUnitaryCircuitWithin (X := WithQubits X A) (Geometry.sitesAndPairs _ 1 1)
        ((nearRegion G S T Z (sweepRadius κ n)).disjSum W)
        (10 * s * (t * (κ * κ + 1) + k + 1) * letterCost d κ)
        (reflectionGates d κ n M) U ∧
      ∀ x : EuclideanSpace ℂ (Config X), (∀ e, Disjoint Z (T e) →
        toEuclideanCLM (𝕜 := ℂ) (((Q.interpolate u).parent P).term e) x = 0) →
        ‖toEuclideanCLM (𝕜 := ℂ) U (addZeros X _ x) -
          addZeros X _ (phaseReflection b (stateAt Q Ω u) x)‖ ≤
            2 * (η * ‖x‖) := by
  classical
  set Q' := Q.interpolate u
  have hQ' : Q'.IsBounded q₀ := hQ.interpolate hq _
  have hpos := parent_positive Q' P hP
  have hq0 := hQ.pos
  set τ := (q₀⁻¹ ^ κ) ^ 2 with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨col, hcol, hcol'⟩ := exists_termColoring hG
  obtain ⟨C, B, W', hCBW, hCB, hCW, hBW, hC, hB, hW'⟩ := exists_registers (W := W) (a := t * M)
    (b := l'.length) (c := t * M + l'.length - 1) (by omega)
  have hrad : ((1 : ℝ) + 2 * κ * (2 * s * (t * (κ * κ + 1)) : ℕ)) = (sweepRadius κ n : ℕ) := by
    rw [sweepRadius, ← hn]; push_cast; ring
  obtain ⟨U, hU, hUx⟩ := exists_groundStateReflection_circuit (X := X) (A := A) (σ := κ) (d := d)
    (χ := κ * κ + 1) (g := κ * κ) (M := t * M) (k := k) hd hX
    (h := fun e ↦ (hpos e).isHermitian.supportProj)
    (fun e ↦ (hpos e).isHermitian.supportProj_idem)
    (fun e ↦ (hpos e).isHermitian.supportProj_isHermitian) (D := fun e ↦ region S (T e))
    (fun e ↦ supportProj_mem_supportedOperators _ ((Q'.parent P).mem e)) hG.card_region
    (v := stateAt Q Ω u) (filteredState_norm _ hΩ)
    (fun e ↦ supportProj_apply_eq_zero (hpos e) (parent_term_stateAt Q hP hΩ hker u e))
    col hcol hcol' (card_overlapping_le hG) (γ := g / τ) (by positivity)
    (fun x hx ↦ by
      have h2 : (⟪x, toEuclideanCLM (𝕜 := ℂ) (Q'.parent P).hamiltonian x⟫_ℂ).re ≤
          τ * (⟪x, (∑ e, toEuclideanCLM (𝕜 := ℂ) (hpos e).isHermitian.supportProj) x⟫_ℂ).re := by
        rw [LocalInteraction.hamiltonian, map_sum, _root_.sum_apply,
          _root_.sum_apply, inner_sum, inner_sum, Complex.re_sum, Complex.re_sum,
          Finset.mul_sum]
        exact Finset.sum_le_sum fun e _ ↦ re_inner_le_supportProj (hpos e)
          (hQ'.norm_parent_term_le hq (hP1 e) (hG.card_touching e)) x
      rw [div_mul_eq_mul_div, div_le_iff₀ hτ0, mul_comm _ τ]
      exact (hgap x hx).trans h2)
    (t := t) ht (s := s) (l' := l') hl' hls hs (η := η) hη0 hη
    (K := fun j ↦ nearTerms G T Z (1 + 2 * κ * j))
    (fun i j hij ↦ nearTerms_mono Z (by gcongr))
    (fun j e he f hf ↦ disjoint_region_of_notMem_nearTerms hG Z j he hf) hb
    (C := C) (B := B) (W := W') hCB hCW hBW (Nat.mul_pos ht hM1) hC hB
    (by rw [hW']; have := Nat.mul_pos ht hM1; omega) hk
    (Nat.mul_le_mul_left t (by simpa only [hrad] using hM))
    (R := nearRegion G S T Z (sweepRadius κ n))
    (fun e he ↦ by
      simp only [hrad] at he
      exact Finset.subset_biUnion_of_mem (fun e ↦ region S (T e)) he)
  refine ⟨U, hU.mono (Finset.disjSum_mono subset_rfl hCBW)
    (le_of_eq (by rw [letterCost])) (le_of_eq (by rw [reflectionGates, letterCost, ← hn]; ring)),
    fun x hx ↦ hUx x fun e he ↦ ?_⟩
  refine supportProj_apply_eq_zero (hpos e) (hx e ?_)
  by_contra h
  exact he (mem_nearTerms_of_not_disjoint (by simp) h)

/-- The phase reflection about the state with the parameters `u`, on vectors annihilated by the
parent terms that do not meet `Z`. -/
private theorem exists_reflection {Q : CommutingFilters X S} {q₀ : ℝ} (hQ : Q.IsBounded q₀)
    (hq : q₀ ≤ 1) (m : ReflectionMethod) {G : SimpleGraph V} {κ d : ℕ}
    (hG : BoundedGeometry G S T κ) (hd : 1 ≤ d) (hX : ∀ v, Fintype.card (X v) ≤ d)
    {P : Interaction X T} (hP : ∀ e, (P.term e).PosSemidef)
    (hP1 : ∀ e, ‖P.term e‖ ≤ 1) {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) {g : ℝ} (hg : 0 < g)
    {u : Fin N → unitInterval} (hgap : ∀ y : EuclideanSpace ℂ (Config X),
      ⟪stateAt Q Ω u, y⟫_ℂ = 0 → g * ‖y‖ ^ 2 ≤ (⟪y, toEuclideanCLM (𝕜 := ℂ)
        ((Q.interpolate u).parent P).hamiltonian y⟫_ℂ).re)
    (Z : Finset V) {s : ℕ} (hs : 1 ≤ s) {M k : ℕ} (hM1 : 1 ≤ M) (hk : registerSize m s M ≤ 2 ^ k)
    (hM : (nearTerms G T Z (sweepRadius κ s)).card ≤ M)
    {A : Type} [Fintype A] [DecidableEq A] {W : Finset A} (hW : 2 * registerSize m s M ≤ W.card)
    {b : ℂ} (hb : ‖1 - b‖ = 1) :
    ∃ U, IsUnitaryCircuitWithin (X := WithQubits X A) (Geometry.sitesAndPairs _ 1 1)
        ((nearRegion G S T Z (sweepRadius κ s)).disjSum W) (reflectionDepth m d κ s k)
        (reflectionGates d κ s M) U ∧
      ∀ x : EuclideanSpace ℂ (Config X), (∀ e, Disjoint Z (T e) →
        toEuclideanCLM (𝕜 := ℂ) (((Q.interpolate u).parent P).term e) x = 0) →
        ‖toEuclideanCLM (𝕜 := ℂ) U (addZeros X _ x) -
          addZeros X _ (phaseReflection b (stateAt Q Ω u) x)‖ ≤
            4 * (sweepFactor m q₀ g κ ^ s * ‖x‖) := by
  have hq0 := hQ.pos
  cases m with
  | direct =>
    have h := exists_reflection_of_polynomial hQ hq hG hd hX hP hP1 hΩ hker hg hgap Z (t := s)
      (s := 1) (n := s) (M := M) (k := k) (W := W) hs le_rfl (one_mul s)
      (l' := [1]) (by simp) (by simp)
      (η := sweepContraction q₀ g κ ^ s) (pow_nonneg (sweepContraction_pos hg.le κ).le _)
      (fun x hx hx' ↦ by
        rw [eval_walkPoly_averagePoly_one hx (hx'.trans (pow_le_one₀
          (sweepContraction_pos hg.le κ).le (sweepContraction_lt_one hq0 hg κ).le)),
          abs_of_nonneg hx]
        exact hx') hM1 (by simpa [registerSize] using hk) hM (by simpa [registerSize] using hW) hb
    obtain ⟨U, hU, hUx⟩ := h
    refine ⟨U, hU.mono subset_rfl (le_of_eq (by rw [reflectionDepth, mul_one])) le_rfl,
      fun x hx ↦ (hUx x hx).trans ?_⟩
    have := mul_nonneg (pow_nonneg (sweepFactor_nonneg .direct q₀ hg.le κ) s) (norm_nonneg x)
    change 2 * (sweepFactor .direct q₀ g κ ^ s * ‖x‖) ≤ _
    linarith
  | walk =>
    set w := walkExponent q₀ g κ
    set r := s / 2 ^ w
    have hrs : r * 2 ^ w ≤ s := Nat.div_mul_le_self _ _
    have hlen : (averageExponents w r).length ≤ s := by
      rw [length_averageExponents]
      exact (Nat.mul_le_mul_left r Nat.lt_two_pow_self.le).trans hrs
    have h := exists_reflection_of_polynomial hQ hq hG hd hX hP hP1 hΩ hker hg hgap Z (t := 1)
      (s := s) (n := s) (M := M) (k := k) (W := W) le_rfl hs (mul_one s)
      (l' := averageExponents w r)
      (fun n hn ↦ one_le_of_mem_averageExponents hn) ((sum_averageExponents_le w r).trans hrs)
      (η := (1 / 2) ^ r) (by positivity)
      (fun x hx hx' ↦ abs_eval_walkPoly_averagePoly_le (g := 1 - sweepContraction q₀ g κ)
        (sub_pos.mpr (sweepContraction_lt_one hq0 hg κ))
        (by norm_num) (one_le_walkExponent hq0 hg κ) hx (by
          rw [pow_one] at hx'; rw [sub_sub_cancel]; exact hx')) hM1
      (by simp only [registerSize] at hk; omega) hM
      (by simp only [registerSize] at hW; omega) hb
    obtain ⟨U, hU, hUx⟩ := h
    refine ⟨U, hU.mono subset_rfl (le_of_eq (by rw [reflectionDepth, one_mul])) le_rfl,
      fun x hx ↦ (hUx x hx).trans ?_⟩
    have := mul_le_mul_of_nonneg_right (half_pow_le q₀ g κ s) (norm_nonneg x)
    linarith

/-- **The circuit for a switch.** Let the filters inside `Z` be switched in `J` steps with the gap
`g`. With `s` sweeps for each reflection, the first state is taken to the last one by `2 J` phase
reflections, up to a phase and an error `16 J θ^s`. The circuit acts on the parent terms at distance
`O(s)` from `Z`, and has `O(J s M)` two-site gates, where `M` bounds the number of these terms. If
all sweeps are measured together, then `θ = e^{-O(g)}`, the depth is `O(J (s + k))` and the number
of qubits is `2 (s M + 1) ≤ 2^(k+1)`. With a quantum walk `θ = e^{-O(√g)}`, the depth is `O(J s k)`
and the number of qubits is `2 (M + s) ≤ 2^(k+1)`. This replaces the adiabatic evolution of
arXiv:1508.00570v2, Eqs. (7)–(9). -/
theorem exists_switch_circuit {Q : CommutingFilters X S} {q₀ : ℝ} (hQ : Q.IsBounded q₀)
    (hq : q₀ ≤ 1) (m : ReflectionMethod) {G : SimpleGraph V} {κ d : ℕ}
    (hG : BoundedGeometry G S T κ) (hd : 1 ≤ d) (hX : ∀ v, Fintype.card (X v) ≤ d)
    {P : Interaction X T} (hP : ∀ e, (P.term e).PosSemidef)
    (hP1 : ∀ e, ‖P.term e‖ ≤ 1) {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) {g : ℝ} (hg : 0 < g) {J : ℕ}
    {Z : Finset V} {u u' : Fin N → unitInterval} (hsw : IsSwitch Q P Ω g J Z u u')
    {s : ℕ} (hs : 1 ≤ s) {M k : ℕ} (hM1 : 1 ≤ M) (hk : registerSize m s M ≤ 2 ^ k)
    (hM : (nearTerms G T Z (sweepRadius κ s)).card ≤ M)
    {A : Type} [Fintype A] [DecidableEq A] {W : Finset A} (hW : 2 * registerSize m s M ≤ W.card) :
    ∃ U, IsUnitaryCircuitWithin (X := WithQubits X A) (Geometry.sitesAndPairs _ 1 1)
        ((nearRegion G S T Z (sweepRadius κ s)).disjSum W)
        (J * (2 * reflectionDepth m d κ s k)) (J * (2 * reflectionGates d κ s M)) U ∧
      ∃ μ : ℂ, ‖μ‖ = 1 ∧
        ‖toEuclideanCLM (𝕜 := ℂ) U (addZeros X _ (stateAt Q Ω u)) -
          μ • addZeros X _ (stateAt Q Ω u')‖ ≤ J * (16 * sweepFactor m q₀ g κ ^ s) := by
  obtain ⟨w, rfl, rfl, hwZ, hgap, hov⟩ := hsw
  set T₁ := reflectionDepth m d κ s k
  set K₁ := reflectionGates d κ s M
  set θ := sweepFactor m q₀ g κ ^ s
  have hθ : 0 ≤ θ := pow_nonneg (sweepFactor_nonneg m q₀ hg.le κ) _
  let ψ : ℕ → EuclideanSpace ℂ (Config X) := fun j ↦ stateAt Q Ω (w j)
  have hψ1 : ∀ j, ‖ψ j‖ = 1 := fun j ↦ filteredState_norm _ hΩ
  -- one step
  have step : ∀ j < J, ∃ U, IsUnitaryCircuitWithin
      (X := WithQubits X A) (Geometry.sitesAndPairs _ 1 1)
      ((nearRegion G S T Z (sweepRadius κ s)).disjSum W) (2 * T₁) (2 * K₁) U ∧
      ∃ μ : ℂ, ‖μ‖ = 1 ∧ ‖toEuclideanCLM (𝕜 := ℂ) U (addZeros X _ (ψ j)) -
        μ • addZeros X _ (ψ (j + 1))‖ ≤ 16 * θ := by
    intro j hj
    obtain ⟨a, b, μ, ha, hb, hμ, hab⟩ := exists_phaseReflection_eq (hψ1 j) (hov j hj)
    obtain ⟨Ua, hUa, hUax⟩ := exists_reflection hQ hq m hG hd hX hP hP1 hΩ hker hg (hgap j hj.le)
      Z hs hM1 hk hM hW ha
    obtain ⟨Ub, hUb, hUbx⟩ := exists_reflection hQ hq m hG hd hX hP hP1 hΩ hker hg (hgap (j + 1) hj)
      Z hs hM1 hk hM hW hb
    have hfar : ∀ i i' : ℕ, ∀ e, Disjoint Z (T e) → toEuclideanCLM (𝕜 := ℂ)
        (((Q.interpolate (w i)).parent P).term e) (ψ i') = 0 := fun i i' e he ↦ by
      rw [Q.parent_term_congr P (u' := w i') fun n hn ↦ ?_]
      · exact parent_term_stateAt Q hP hΩ hker (w i') e
      · have h1 : ¬ S n ⊆ Z := fun h ↦ hn (he.mono_left h)
        rw [hwZ i n h1, hwZ i' n h1]
    set y := phaseReflection b (ψ (j + 1)) (ψ j) with hy
    have hyn : ‖y‖ ≤ 3 := by
      rw [hy, phaseReflection]
      refine (norm_sub_le _ _).trans ?_
      have h1 := norm_inner_le_norm (𝕜 := ℂ) (ψ (j + 1)) (ψ j)
      rw [hψ1, hψ1, mul_one] at h1
      rw [norm_smul, norm_mul, hψ1, hψ1]
      have := mul_le_mul (norm_phaseReflection_coeff_le hb) h1 (norm_nonneg _) zero_le_two
      linarith
    have h1 := hUbx (ψ j) (hfar _ _)
    have h2 := hUax y fun e he ↦ by
      rw [hy, phaseReflection, map_sub, map_smul, hfar _ _ e he, hfar _ _ e he, smul_zero, sub_zero]
    have hab' : phaseReflection a (stateAt Q Ω (w j)) y = μ • ψ (j + 1) := hab
    rw [hab', map_smul] at h2
    refine ⟨Ua * Ub, (hUa.mul hUb).mono subset_rfl (two_mul T₁).ge (two_mul K₁).ge, μ, hμ, ?_⟩
    have e : toEuclideanCLM (𝕜 := ℂ) (Ua * Ub) (addZeros X _ (ψ j)) -
        μ • addZeros X _ (ψ (j + 1)) = toEuclideanCLM (𝕜 := ℂ) Ua
          (toEuclideanCLM (𝕜 := ℂ) Ub (addZeros X _ (ψ j)) - addZeros X _ y) +
        (toEuclideanCLM (𝕜 := ℂ) Ua (addZeros X _ y) - μ • addZeros X _ (ψ (j + 1))) := by
      rw [map_mul, mul_apply_eq_comp, map_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_unitary_apply_le hUa.mem_unitaryGroup _).trans h1) h2).trans ?_)
    rw [hψ1]
    nlinarith [mul_le_mul_of_nonneg_left hyn hθ]
  -- all steps
  have all : ∀ j ≤ J, ∃ U, IsUnitaryCircuitWithin
      (X := WithQubits X A) (Geometry.sitesAndPairs _ 1 1)
      ((nearRegion G S T Z (sweepRadius κ s)).disjSum W) (j * (2 * T₁)) (j * (2 * K₁)) U ∧
      ∃ μ : ℂ, ‖μ‖ = 1 ∧ ‖toEuclideanCLM (𝕜 := ℂ) U (addZeros X _ (ψ 0)) -
        μ • addZeros X _ (ψ j)‖ ≤ j * (16 * θ) := by
    intro j
    induction j with
    | zero => exact fun _ ↦ ⟨1, .one _ _ _ _ _, 1, norm_one, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨U, hU, μ, hμ, h1⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨U', hU', μ', hμ', h2⟩ := step j hj
      refine ⟨U' * U, (hU'.mul hU).mono subset_rfl (le_of_eq (by ring))
        (le_of_eq (by ring)), μ * μ', by rw [norm_mul, hμ, hμ', one_mul], ?_⟩
      have e : toEuclideanCLM (𝕜 := ℂ) (U' * U) (addZeros X _ (ψ 0)) -
          (μ * μ') • addZeros X _ (ψ (j + 1)) = toEuclideanCLM (𝕜 := ℂ) U'
            (toEuclideanCLM (𝕜 := ℂ) U (addZeros X _ (ψ 0)) - μ • addZeros X _ (ψ j)) +
          μ • (toEuclideanCLM (𝕜 := ℂ) U' (addZeros X _ (ψ j)) -
            μ' • addZeros X _ (ψ (j + 1))) := by
        rw [map_mul, mul_apply_eq_comp, map_sub, map_smul, smul_sub, smul_smul]; abel
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add
        ((norm_unitary_apply_le hU'.mem_unitaryGroup _).trans h1) ?_).trans
          (b := j * (16 * θ) + 16 * θ) (by push_cast; linarith))
      rw [norm_smul, hμ, one_mul]
      exact h2
  exact all J le_rfl

end TNLean.PEPS.CommutingFilters
