/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.StageRegion
public import QICLean.Analysis.Projection.PosSemidefSupport
public import QICLean.Circuit.Protocol.GroundStateReflection

/-!
# One filter by phase reflections

The setting is that of Ge, Molnár and Cirac, arXiv:1508.00570v2, Eqs. (3)–(9): commuting filters
`Q_1, …, Q_N` act on the ground state `Ω` of a sum of local constraints, and are switched on one
after the other. The construction here is not the one of the source. Instead of an adiabatic
evolution, the state with the filter `n` at the value `t` is taken to the state at the value `t'` by
two phase reflections. This is possible without error if the overlap of the two states is at least
`1/2`, which holds for `|t' - t| ≤ q₀/3`. Each reflection is performed by sweeps through the
projections onto the kernels of the local parent terms, and only the terms in the light cone of the
filter `n` are needed.

## Main results

* `CommutingFilters.exists_stage_reflection_circuit` — the circuit for the filter `n`.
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

omit [Fintype V] in
/-- The constraints near a filter, enlarged by one range of the interaction. -/
theorem disjoint_region_of_notMem_localTerms (hG : BoundedGeometry G S T κ) (n : Fin N) (j : ℕ)
    {e f : E} (he : e ∉ localTerms G S T n (1 + 2 * κ * (j + 1 : ℕ)))
    (hf : f ∈ localTerms G S T n (1 + 2 * κ * j)) :
    Disjoint (region S (T e)) (region S (T f)) := by
  by_contra hne
  obtain ⟨w, hwe, hwf⟩ := Finset.not_disjoint_iff.mp hne
  obtain ⟨i, hi⟩ := hG.touching_nonempty e
  obtain ⟨xe, -, hxe⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
  refine he ?_
  simp only [localTerms, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
  obtain ⟨xf, hxf, y, hy, k, hk, hkρ⟩ := hf
  refine ⟨xe, hxe, y, hy, κ + (κ + k), ?_, ?_⟩
  · push_cast
    refine (G.edist_triangle (v := w)).trans (add_le_add
      (hG.diam_region e xe (Finset.mem_union_left _ hxe) w hwe) ?_)
    exact (G.edist_triangle (v := xf)).trans (add_le_add
      (hG.diam_region f w hwf xf (Finset.mem_union_left _ hxf)) hk)
  · push_cast at hkρ ⊢; linarith

omit [Fintype V] [DecidableEq V] in
theorem localTerms_mono (n : Fin N) {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    localTerms G S T n ρ ⊆ localTerms G S T n ρ' := by
  intro e he
  simp only [localTerms, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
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

/-- The normalized state with the filters before `n` on, the filter `n` at the value `t` and the
others off. -/
def stageState (Q : CommutingFilters X S) (Ω : EuclideanSpace ℂ (Config X)) (n : Fin N)
    (t : unitInterval) : EuclideanSpace ℂ (Config X) :=
  (Q.interpolate (stage n t)).filteredState Ω

/-- Nearby values of one filter give states with an overlap at least `1/2`. -/
theorem half_le_overlap_stageState {Q : CommutingFilters X S} {q₀ : ℝ} (hQ : Q.IsBounded q₀)
    (hq : q₀ ≤ 1) {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0) (n : Fin N) {t t' : unitInterval}
    (h : |(t' : ℝ) - t| ≤ q₀ / 3) :
    1 / 2 ≤ ‖⟪stageState Q Ω n t', stageState Q Ω n t⟫_ℂ‖ := by
  classical
  have hq0 := hQ.pos
  set y := toEuclideanCLM (𝕜 := ℂ)
    ((Q.interpolate (stage n 0)).product (Finset.univ.erase n)) Ω with hy
  have hz : ∀ t : unitInterval, toEuclideanCLM (𝕜 := ℂ)
      ((Q.interpolate (stage n t)).product Finset.univ) Ω =
        toEuclideanCLM (𝕜 := ℂ) (Q.interpolateTerm n t) y := fun t ↦ by
    have h1 : (Q.interpolate (stage n t)).term n = Q.interpolateTerm n t := by
      change Q.interpolateTerm n (stage n t n) = _
      rw [stage, Function.update_self]
    have h2 : (Q.interpolate (stage n t)).product (Finset.univ.erase n) =
        (Q.interpolate (stage n 0)).product (Finset.univ.erase n) :=
      product_congr fun i hi ↦ by
        change Q.interpolateTerm i (stage n t i) = Q.interpolateTerm i (stage n 0 i)
        rw [stage, stage, Function.update_of_ne (Finset.ne_of_mem_erase hi),
          Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have h3 : (Q.interpolate (stage n t)).product Finset.univ =
        (Q.interpolate (stage n t)).term n *
          (Q.interpolate (stage n t)).product (Finset.univ.erase n) :=
      (Finset.mul_noncommProd_erase _ (Finset.mem_univ n) _ _).symm
    rw [h3, h1, h2, map_mul, mul_apply_eq_comp]
  have hz0 : toEuclideanCLM (𝕜 := ℂ) (Q.interpolateTerm n t) y ≠ 0 := by
    intro h0
    have h1 := (Q.interpolate (stage n t)).filteredState_norm hΩ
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
  rw [stageState, stageState, filteredState, filteredState, hz t, hz t']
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

/-- The kernel and the gap of the parent Hamiltonian at the value `t` of the filter `n`. -/
private theorem stageState_gap {Q : CommutingFilters X S} {q₀ : ℝ} (hQ : Q.IsBounded q₀)
    (hq : q₀ ≤ 1) {P : Interaction X T} (hP : ∀ e, (P.term e).PosSemidef)
    {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) {δ : ℝ} (hδ : 0 ≤ δ) (n : Fin N)
    (hgap : IsGapped ((Q.interpolate (prefixStage N n)).parent P).hamiltonian 0 δ)
    (t : unitInterval) {y : EuclideanSpace ℂ (Config X)} (hy : ⟪stageState Q Ω n t, y⟫_ℂ = 0) :
    q₀ ^ 2 * δ * ‖y‖ ^ 2 ≤ (⟪y, toEuclideanCLM (𝕜 := ℂ)
      ((Q.interpolate (stage n t)).parent P).hamiltonian y⟫_ℂ).re := by
  rw [← stage_zero n] at hgap
  obtain ⟨w, hw, hw0, hgap'⟩ := quadratic_gap_interpolate hQ hq P hP (prefixStage N n) n hδ
    (filteredState_norm (Q.interpolate (stage n 0)) hΩ)
    ((parent_apply_eq_zero_iff hP hker hΩ _).mpr ⟨1, (one_smul _ _).symm⟩)
    (fun y hy ↦ quadratic_gap_of_isGapped hP hker hΩ hgap hy) t
  refine hgap' y ?_
  obtain ⟨c, hc⟩ := (parent_apply_eq_zero_iff hP hker hΩ w).mp hw0
  rw [hc, inner_smul_left]
  exact mul_eq_zero_of_right _ hy

set_option linter.unusedFintypeInType false in
/-- Every parent term annihilates the state. -/
private theorem parent_term_stageState (Q : CommutingFilters X S) {P : Interaction X T}
    (hP : ∀ e, (P.term e).PosSemidef) {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) (n : Fin N) (t : unitInterval)
    (e : E) : toEuclideanCLM (𝕜 := ℂ) (((Q.interpolate (stage n t)).parent P).term e)
      (stageState Q Ω n t) = 0 := by
  have h := (parent_apply_eq_zero_iff (Q := Q.interpolate (stage n t)) hP hker hΩ _).mpr
    ⟨1, (one_smul _ _).symm⟩
  exact congrArg (WithLp.toLp 2) ((Interaction.hamiltonian_mulVec_eq_zero_iff
    (parent_positive _ P hP)).mp (congrArg WithLp.ofLp h) e)

omit [Fintype E] in
/-- Terms not meeting the filter `n` do not depend on its value. -/
private theorem parent_term_stage_eq (Q : CommutingFilters X S) (P : Interaction X T) (n : Fin N)
    {e : E} (h : n ∉ touching S (T e)) (t t' : unitInterval) :
    ((Q.interpolate (stage n t)).parent P).term e =
      ((Q.interpolate (stage n t')).parent P).term e := by
  rw [parent_term_of_notMem _ P h, parent_term_of_notMem _ P h, stage, stage, restTerm_update,
    restTerm_update]

/-- The contraction factor of one sweep. -/
def sweepFactor (q₀ δ : ℝ) (κ : ℕ) : ℝ :=
  (√(1 + q₀ ^ 2 * δ / (q₀⁻¹ ^ κ) ^ 2 / (((κ * κ : ℕ) : ℝ) + 1) ^ 2))⁻¹

theorem sweepFactor_nonneg (q₀ δ : ℝ) (κ : ℕ) : 0 ≤ sweepFactor q₀ δ κ :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- The number of two-site gates for one projection. -/
def letterCost (d κ : ℕ) : ℕ := 24576 * (2 * d) ^ (2 * κ)

/-- The phase reflection about the state at the value `t`, on the states at all values of the filter
`n`. -/
private theorem exists_reflection {Q : CommutingFilters X S} {q₀ : ℝ} (hQ : Q.IsBounded q₀)
    (hq : q₀ ≤ 1) {G : SimpleGraph V} {κ d : ℕ} (hG : BoundedGeometry G S T κ) (hd : 1 ≤ d)
    (hX : ∀ v, Fintype.card (X v) ≤ d) {P : Interaction X T} (hP : ∀ e, (P.term e).PosSemidef)
    (hP1 : ∀ e, ‖P.term e‖ ≤ 1) {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) {δ : ℝ} (hδ : 0 ≤ δ) (n : Fin N)
    (hgap : IsGapped ((Q.interpolate (prefixStage N n)).parent P).hamiltonian 0 δ)
    (s : ℕ) {M k : ℕ} (hk : M + 1 ≤ 2 ^ k)
    (hM : s * (localTerms G S T n (1 + 2 * κ * (s * (κ * κ + 1) : ℕ))).card ≤ M + 1)
    (t : unitInterval) {b : ℂ} (hb : ‖1 - b‖ = 1) :
    ∃ U, IsUnitaryCircuitWithin (X := WithQubits X (Fin N × (Fin (M + 1) ⊕ Fin M)))
        (Geometry.sitesAndPairs _ 1 1)
        ((stageRegion G S T n (1 + 2 * κ * (s * (κ * κ + 1) : ℕ))).disjSum ({n} ×ˢ Finset.univ))
        ((2 * (s * (κ * κ + 1)) + 2 * k + 1) * letterCost d κ) (5 * (M + 1) * letterCost d κ) U ∧
      ∀ x : EuclideanSpace ℂ (Config X), (∀ e, n ∉ touching S (T e) →
        toEuclideanCLM (𝕜 := ℂ) (((Q.interpolate (stage n t)).parent P).term e) x = 0) →
        ‖toEuclideanCLM (𝕜 := ℂ) U (addZeros X _ x) -
          addZeros X _ (phaseReflection b (stageState Q Ω n t) x)‖ ≤
            2 * (sweepFactor q₀ δ κ ^ s * ‖x‖) := by
  classical
  set Q' := Q.interpolate (stage n t)
  have hQ' : Q'.IsBounded q₀ := hQ.interpolate hq _
  have hpos := parent_positive Q' P hP
  have hq0 := hQ.pos
  set τ := (q₀⁻¹ ^ κ) ^ 2 with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨col, hcol, hcol'⟩ := exists_termColoring hG
  let B := Fin N × (Fin (M + 1) ⊕ Fin M)
  let C : Finset B := {n} ×ˢ Finset.univ.map Function.Embedding.inl
  let W : Finset B := {n} ×ˢ Finset.univ.map Function.Embedding.inr
  have hCW : Disjoint C W := by
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨m, a⟩ h1 h2
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_product.mp h1).2
    obtain ⟨i', -, h⟩ := Finset.mem_map.mp (Finset.mem_product.mp h2).2
    exact Sum.inr_ne_inl h
  have hCWu : C ∪ W = {n} ×ˢ Finset.univ := by
    ext ⟨m, a⟩
    refine ⟨fun h ↦ Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, fun h ↦ ?_⟩
    · exact (Finset.mem_union.mp h).elim (fun h ↦ (Finset.mem_product.mp h).1)
        fun h ↦ (Finset.mem_product.mp h).1
    · have hm := (Finset.mem_product.mp h).1
      rcases a with a | a
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨hm, Finset.mem_map_of_mem _ (Finset.mem_univ a)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨hm, Finset.mem_map_of_mem _ (Finset.mem_univ a)⟩)
  obtain ⟨U, hU, hUx⟩ := exists_groundStateReflection_circuit (X := X) (A := B) (σ := κ) (d := d)
    (χ := κ * κ + 1) (g := κ * κ) (M := M + 1) (k := k) hd hX
    (h := fun e ↦ (hpos e).isHermitian.supportProj)
    (fun e ↦ (hpos e).isHermitian.supportProj_idem)
    (fun e ↦ (hpos e).isHermitian.supportProj_isHermitian) (D := fun e ↦ region S (T e))
    (fun e ↦ supportProj_mem_supportedOperators _ ((Q'.parent P).mem e)) hG.card_region
    (v := stageState Q Ω n t) (filteredState_norm _ hΩ)
    (fun e ↦ supportProj_apply_eq_zero (hpos e) (parent_term_stageState Q hP hΩ hker n t e))
    col hcol hcol' (card_overlapping_le hG) (γ := q₀ ^ 2 * δ / τ) (by positivity)
    (fun x hx ↦ by
      have h1 := stageState_gap hQ hq hP hΩ hker hδ n hgap t hx
      have h2 : (⟪x, toEuclideanCLM (𝕜 := ℂ) (Q'.parent P).hamiltonian x⟫_ℂ).re ≤
          τ * (⟪x, (∑ e, toEuclideanCLM (𝕜 := ℂ) (hpos e).isHermitian.supportProj) x⟫_ℂ).re := by
        rw [Interaction.hamiltonian, map_sum, _root_.sum_apply,
          _root_.sum_apply, inner_sum, inner_sum, Complex.re_sum, Complex.re_sum,
          Finset.mul_sum]
        exact Finset.sum_le_sum fun e _ ↦ re_inner_le_supportProj (hpos e)
          (hQ'.norm_parent_term_le hq (hP1 e) (hG.card_touching e)) x
      rw [div_mul_eq_mul_div, div_le_iff₀ hτ0, mul_comm _ τ]
      exact h1.trans h2)
    s (K := fun j ↦ localTerms G S T n (1 + 2 * κ * j))
    (fun i j hij ↦ localTerms_mono n (by gcongr))
    (fun j e he f hf ↦ disjoint_region_of_notMem_localTerms hG n j he hf) hb
    (C := C) (W := W) hCW (Nat.le_add_left 1 M) (by simp [C]) (by simp [W]) hk hM
    (R := stageRegion G S T n (1 + 2 * κ * (s * (κ * κ + 1) : ℕ)))
    (fun e he ↦ Finset.subset_biUnion_of_mem (fun e ↦ region S (T e)) he)
  rw [hCWu] at hU
  refine ⟨U, hU, fun x hx ↦ hUx x fun e he ↦ ?_⟩
  refine supportProj_apply_eq_zero (hpos e) (hx e fun h ↦ he ?_)
  exact mem_localTerms_of_touching (by simp) h

/-- **The circuit for one filter.** Let `J ≥ 3/q₀`. With `s` sweeps for each reflection, the state
with the first `n` filters is taken to the state with the first `n + 1` filters by `2 J` phase
reflections, up to a phase and an error `8 J θ^s`, where `θ` is the contraction factor of one
sweep. The circuit acts on the parent terms at distance `O(s)` from the filter `n` and on `2M + 1`
qubits, and has depth `O(s + k)` and `O(M)` two-site gates, where `M + 1 ≤ 2^k` bounds the number of
projections in the `s` sweeps. This replaces the adiabatic evolution of arXiv:1508.00570v2,
Eqs. (7)–(9). -/
theorem exists_stage_reflection_circuit {Q : CommutingFilters X S} {q₀ : ℝ} (hQ : Q.IsBounded q₀)
    (hq : q₀ ≤ 1) {G : SimpleGraph V} {κ d : ℕ} (hG : BoundedGeometry G S T κ) (hd : 1 ≤ d)
    (hX : ∀ v, Fintype.card (X v) ≤ d) {P : Interaction X T} (hP : ∀ e, (P.term e).PosSemidef)
    (hP1 : ∀ e, ‖P.term e‖ ≤ 1) {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) {δ : ℝ} (hδ : 0 ≤ δ) (n : Fin N)
    (hgap : IsGapped ((Q.interpolate (prefixStage N n)).parent P).hamiltonian 0 δ)
    {J : ℕ} (hJ : 3 / q₀ ≤ J) (s : ℕ) {M k : ℕ} (hk : M + 1 ≤ 2 ^ k)
    (hM : s * (localTerms G S T n (1 + 2 * κ * (s * (κ * κ + 1) : ℕ))).card ≤ M + 1) :
    ∃ U, IsUnitaryCircuitWithin (X := WithQubits X (Fin N × (Fin (M + 1) ⊕ Fin M)))
        (Geometry.sitesAndPairs _ 1 1)
        ((stageRegion G S T n (1 + 2 * κ * (s * (κ * κ + 1) : ℕ))).disjSum ({n} ×ˢ Finset.univ))
        (J * (2 * ((2 * (s * (κ * κ + 1)) + 2 * k + 1) * letterCost d κ)))
        (J * (2 * (5 * (M + 1) * letterCost d κ))) U ∧
      ∃ μ : ℂ, ‖μ‖ = 1 ∧
        ‖toEuclideanCLM (𝕜 := ℂ) U
          (addZeros X _ ((Q.interpolate (prefixStage N n)).filteredState Ω)) -
          μ • addZeros X _ ((Q.interpolate (prefixStage N (n + 1))).filteredState Ω)‖ ≤
            J * (8 * sweepFactor q₀ δ κ ^ s) := by
  have hq0 := hQ.pos
  have hJ0 : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJ
  set ρ := 1 + 2 * (κ : ℝ) * (s * (κ * κ + 1) : ℕ)
  set K := letterCost d κ
  set T₁ := (2 * (s * (κ * κ + 1)) + 2 * k + 1) * K
  set K₁ := 5 * (M + 1) * K
  set θ := sweepFactor q₀ δ κ ^ s
  have hθ : 0 ≤ θ := pow_nonneg (sweepFactor_nonneg _ _ _) _
  let u : ℕ → unitInterval := fun j ↦ Set.projIcc 0 1 zero_le_one (j / J)
  have hu : ∀ j ≤ J, (u j : ℝ) = j / J := fun j hj ↦ by
    have : (j : ℝ) / J ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hJ0).mpr (by exact_mod_cast hj)⟩
    simp only [u, Set.projIcc_of_mem _ this]
  let ψ : ℕ → EuclideanSpace ℂ (Config X) := fun j ↦ stageState Q Ω n (u j)
  have hψ1 : ∀ j, ‖ψ j‖ = 1 := fun j ↦ filteredState_norm _ hΩ
  -- one step
  have step : ∀ j < J, ∃ U, IsUnitaryCircuitWithin
      (X := WithQubits X (Fin N × (Fin (M + 1) ⊕ Fin M))) (Geometry.sitesAndPairs _ 1 1)
      ((stageRegion G S T n ρ).disjSum ({n} ×ˢ Finset.univ)) (2 * T₁) (2 * K₁) U ∧
      ∃ μ : ℂ, ‖μ‖ = 1 ∧ ‖toEuclideanCLM (𝕜 := ℂ) U (addZeros X _ (ψ j)) -
        μ • addZeros X _ (ψ (j + 1))‖ ≤ 8 * θ := by
    intro j hj
    have hov := half_le_overlap_stageState hQ hq hΩ n (t := u j) (t' := u (j + 1)) (by
      rw [hu _ hj, hu _ hj.le, ← sub_div, Nat.cast_succ, add_sub_cancel_left,
        abs_of_nonneg (by positivity)]
      rw [div_le_iff₀ hq0] at hJ
      rw [div_le_div_iff₀ hJ0 (by norm_num)]; linarith)
    obtain ⟨a, b, μ, ha, hb, hμ, hab⟩ := exists_phaseReflection_eq (hψ1 j) hov
    obtain ⟨Ua, hUa, hUax⟩ := exists_reflection hQ hq hG hd hX hP hP1 hΩ hker hδ n hgap s hk hM
      (u j) ha
    obtain ⟨Ub, hUb, hUbx⟩ := exists_reflection hQ hq hG hd hX hP hP1 hΩ hker hδ n hgap s hk hM
      (u (j + 1)) hb
    have hfar : ∀ i i' : ℕ, ∀ e, n ∉ touching S (T e) → toEuclideanCLM (𝕜 := ℂ)
        (((Q.interpolate (stage n (u i))).parent P).term e) (ψ i') = 0 := fun i i' e he ↦ by
      rw [parent_term_stage_eq Q P n he (u i) (u i')]
      exact parent_term_stageState Q hP hΩ hker n (u i') e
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
    have hab' : phaseReflection a (stageState Q Ω n (u j)) y = μ • ψ (j + 1) := hab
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
      (X := WithQubits X (Fin N × (Fin (M + 1) ⊕ Fin M))) (Geometry.sitesAndPairs _ 1 1)
      ((stageRegion G S T n ρ).disjSum ({n} ×ˢ Finset.univ)) (j * (2 * T₁)) (j * (2 * K₁)) U ∧
      ∃ μ : ℂ, ‖μ‖ = 1 ∧ ‖toEuclideanCLM (𝕜 := ℂ) U (addZeros X _ (ψ 0)) -
        μ • addZeros X _ (ψ j)‖ ≤ j * (8 * θ) := by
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
          (b := j * (8 * θ) + 8 * θ) (by push_cast; linarith))
      rw [norm_smul, hμ, one_mul]
      exact h2
  obtain ⟨U, hU, μ, hμ, h⟩ := all J le_rfl
  have hu0 : u 0 = 0 := by simp [u]
  have huJ : u J = 1 := Subtype.ext (by rw [hu J le_rfl, div_self hJ0.ne']; rfl)
  refine ⟨U, hU, μ, hμ, ?_⟩
  rw [← stage_one n, ← stage_zero n, ← hu0, ← huJ]
  exact h

end TNLean.PEPS.CommutingFilters
