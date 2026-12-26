/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.HighTemperature
public import TNLean.PEPS.ParentHamiltonian.Filtered.ReflectionStep
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Switching a block of filters at once

In the scheme of Ge, Molnár and Cirac, arXiv:1508.00570v2, Eqs. (7)–(9), the filters are switched
on one after the other. If the parent Hamiltonians with arbitrary values of the filters in `[0, 1]`
have the gap `δ`, all filters in a block can be switched on together. When all of them are changed
by at most `h`, the energy of the new state in the old Hamiltonian is of the order `M h²`, where `M`
is the number of parent terms that meet the block. The part of the new state orthogonal to the old
one has at least the energy `δ`, so that the overlap is at least `1/2` for `h` of the order
`√(δ/M)`. A block is therefore switched on in a number of steps of the order `√(M/δ)` and not `M`.
This statement is not contained in the source.

## Main results

* `CommutingFilters.half_le_overlap_of_gap` — the overlap of two filtered states.
* `CommutingFilters.isSwitch_block` — a block is switched in `O(√(M/δ))` steps.
-/

@[expose] public section

open Matrix ManyBody QuantumCircuit
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace TNLean.PEPS.CommutingFilters

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V}

omit [Fintype E] in
/-- Products of filters depend on the parameters with a Lipschitz constant equal to the number of
factors. -/
private theorem norm_product_sub_le {Q : CommutingFilters X S} {q₀ : ℝ} (hQ : Q.IsBounded q₀)
    (hq : q₀ ≤ 1) {u u' : Fin N → unitInterval} {h : ℝ}
    (hu : ∀ i, |(u' i : ℝ) - u i| ≤ h) (s : Finset (Fin N)) :
    ‖(Q.interpolate u').product s - (Q.interpolate u).product s‖ ≤ s.card * h := by
  classical
  have hle : ∀ u i, (Q.interpolate u).term i ≤ 1 := fun u i ↦
    Matrix.le_iff.mpr ((hQ.interpolate hq u).le_one i)
  have hQ1 : ∀ i, ‖1 - Q.term i‖ ≤ 1 := fun i ↦ by
    refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ (nonneg_iff_posSemidef.mpr
      (hQ.le_one i))).mpr ?_
    rw [Matrix.le_iff, sub_sub_cancel]
    exact (Q.positive i).posSemidef
  induction s using Finset.induction_on with
  | empty =>
    have h1 : ∀ u, (Q.interpolate u).product ∅ = 1 := fun u ↦ Finset.noncommProd_empty _ _
    rw [h1, h1, sub_self, norm_zero, Finset.card_empty, Nat.cast_zero, zero_mul]
  | insert i s hi ih =>
    have h1 : ∀ u, (Q.interpolate u).product (insert i s) =
        (Q.interpolate u).term i * (Q.interpolate u).product s := fun u ↦
      Finset.noncommProd_insert_of_notMem _ _ _ _ hi
    have h2 : (Q.interpolate u').term i - (Q.interpolate u).term i =
        ((u i - u' i : ℝ) : ℂ) • (1 - Q.term i) := by
      change Q.interpolateTerm i (u' i) - Q.interpolateTerm i (u i) = _
      rw [interpolateTerm, interpolateTerm]
      push_cast
      module
    have h3 : ‖(Q.interpolate u').term i - (Q.interpolate u).term i‖ ≤ h := by
      rw [h2, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hQ1 i)).trans (hu i)
    have h4 : ‖(Q.interpolate u').term i‖ ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg _ (nonneg_iff_posSemidef.mpr
        ((Q.interpolate u').positive i).posSemidef)).mpr (hle u' i)
    have h0 : 0 ≤ h := (abs_nonneg _).trans (hu i)
    rw [h1, h1, Finset.card_insert_of_notMem hi]
    calc _ = ‖(Q.interpolate u').term i * ((Q.interpolate u').product s -
          (Q.interpolate u).product s) + ((Q.interpolate u').term i - (Q.interpolate u).term i) *
            (Q.interpolate u).product s‖ := by congr 1; noncomm_ring
      _ ≤ 1 * (s.card * h) + h * 1 := (norm_add_le _ _).trans (add_le_add
          ((norm_mul_le _ _).trans (by gcongr))
          ((norm_mul_le _ _).trans (by
            gcongr; exact (Q.interpolate u).norm_product_le_one (hle u) s)))
      _ = _ := by push_cast; ring

/-- The Lipschitz constant of the dressing of a constraint that meets at most `κ` filters. -/
def dressingLipschitz (q₀ : ℝ) (κ : ℕ) : ℝ := q₀⁻¹ ^ κ * κ * q₀⁻¹ ^ κ

omit [Fintype E] in
private theorem norm_dressing_sub_le {Q : CommutingFilters X S} {q₀ : ℝ} (hQ : Q.IsBounded q₀)
    (hq : q₀ ≤ 1) {u u' : Fin N → unitInterval} {h : ℝ} (h0 : 0 ≤ h)
    (hu : ∀ i, |(u' i : ℝ) - u i| ≤ h) {Y : Finset V} {κ : ℕ} (hY : (touching S Y).card ≤ κ) :
    ‖(Q.interpolate u).dressing Y - (Q.interpolate u').dressing Y‖ ≤
      dressingLipschitz q₀ κ * h := by
  have hq0 := hQ.pos
  set A := (Q.interpolate u).product (touching S Y)
  set B := (Q.interpolate u').product (touching S Y)
  have hA := (isUnit_iff_isUnit_det _).mp ((Q.interpolate u).product_unit (touching S Y))
  have hB := (isUnit_iff_isUnit_det _).mp ((Q.interpolate u').product_unit (touching S Y))
  have hn : ∀ u, ‖((Q.interpolate u).product (touching S Y))⁻¹‖ ≤ q₀⁻¹ ^ κ := fun u ↦
    ((hQ.interpolate hq u).norm_inv_product_le _).trans
      (pow_le_pow_right₀ ((one_le_inv₀ hq0).mpr hq) hY)
  have e : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
    rw [mul_sub, sub_mul, nonsing_inv_mul _ hA, mul_assoc, mul_nonsing_inv _ hB, mul_one, one_mul]
  change ‖A⁻¹ - B⁻¹‖ ≤ _
  rw [e, dressingLipschitz]
  calc _ ≤ ‖A⁻¹‖ * ‖B - A‖ * ‖B⁻¹‖ :=
        (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ q₀⁻¹ ^ κ * (κ * h) * q₀⁻¹ ^ κ := by
        gcongr
        · exact hn u
        · exact (norm_product_sub_le hQ hq hu _).trans (by gcongr)
        · exact hn u'
    _ = _ := by ring

set_option linter.unusedFintypeInType false in
/-- The energy of a filtered state in a parent term with other values of the filters. -/
private theorem energy_le {Q : CommutingFilters X S} {q₀ : ℝ} (hQ : Q.IsBounded q₀)
    (hq : q₀ ≤ 1) {P : Interaction X T} (hP : ∀ e, (P.term e).PosSemidef)
    (hP1 : ∀ e, ‖P.term e‖ ≤ 1) {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω})
    {u u' : Fin N → unitInterval} {h : ℝ} (h0 : 0 ≤ h) (hu : ∀ i, |(u' i : ℝ) - u i| ≤ h) {κ : ℕ}
    {e : E} (hκ : (touching S (T e)).card ≤ κ) :
    (⟪stateAt Q Ω u', toEuclideanCLM (𝕜 := ℂ) (((Q.interpolate u).parent P).term e)
      (stateAt Q Ω u')⟫_ℂ).re ≤ (dressingLipschitz q₀ κ * h) ^ 2 := by
  set D := (Q.interpolate u).dressing (T e)
  set D' := (Q.interpolate u').dressing (T e)
  set ψ := stateAt Q Ω u'
  have hψ : ‖ψ‖ = 1 := norm_stateAt Q hΩ u'
  have hD : D.IsHermitian := ((Q.interpolate u).product_hermitian _).inv
  have hD' : D'.IsHermitian := ((Q.interpolate u').product_hermitian _).inv
  have hdet := (isUnit_iff_isUnit_det _).mp ((Q.interpolate u').product_unit (touching S (T e)))
  have h1 : toEuclideanCLM (𝕜 := ℂ) (P.term e * D') ψ = 0 := by
    have h2 : toEuclideanCLM (𝕜 := ℂ) (D' * P.term e * D') ψ = 0 :=
      parent_term_stateAt Q hP hΩ hker u' e
    have h3 := congrArg (toEuclideanCLM (𝕜 := ℂ)
      ((Q.interpolate u').product (touching S (T e)))) h2
    have h4 : (Q.interpolate u').product (touching S (T e)) * (D' * P.term e * D') =
        P.term e * D' := by
      change _ * (_⁻¹ * P.term e * D') = _
      rw [mul_assoc _ (P.term e), ← mul_assoc, mul_nonsing_inv _ hdet, one_mul]
    rwa [map_zero, ← mul_apply_eq_comp, ← map_mul, h4] at h3
  have hsym : ∀ {A : Matrix (Config X) (Config X) ℂ}, A.IsHermitian →
      ∀ y z : EuclideanSpace ℂ (Config X), ⟪toEuclideanCLM (𝕜 := ℂ) A y, z⟫_ℂ =
        ⟪y, toEuclideanCLM (𝕜 := ℂ) A z⟫_ℂ := fun hA ↦ isSymmetric_toEuclideanLin_iff.mpr hA
  set y := toEuclideanCLM (𝕜 := ℂ) (D - D') ψ with hy
  have hyn : ‖y‖ ≤ dressingLipschitz q₀ κ * h := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hψ, mul_one, l2_opNorm_toEuclideanCLM]
    exact norm_dressing_sub_le hQ hq h0 hu hκ
  have h2 : toEuclideanCLM (𝕜 := ℂ) (P.term e * D) ψ = toEuclideanCLM (𝕜 := ℂ) (P.term e) y := by
    rw [hy, ← mul_apply_eq_comp, ← map_mul, mul_sub, map_sub, _root_.sub_apply, h1, sub_zero]
  have e1 : ⟪ψ, toEuclideanCLM (𝕜 := ℂ) (((Q.interpolate u).parent P).term e) ψ⟫_ℂ =
      ⟪y, toEuclideanCLM (𝕜 := ℂ) (P.term e) y⟫_ℂ := by
    change ⟪ψ, toEuclideanCLM (𝕜 := ℂ) (D * P.term e * D) ψ⟫_ℂ = _
    rw [mul_assoc, map_mul, mul_apply_eq_comp, ← hsym hD, h2, ← hsym (hP e).isHermitian,
      ← mul_apply_eq_comp, ← map_mul, h2, hsym (hP e).isHermitian]
  rw [e1]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have h3 : ‖toEuclideanCLM (𝕜 := ℂ) (P.term e) y‖ ≤ ‖y‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [l2_opNorm_toEuclideanCLM]; exact hP1 e
  calc _ ≤ ‖y‖ * ‖y‖ := by gcongr
    _ = ‖y‖ ^ 2 := (sq _).symm
    _ ≤ _ := by gcongr

/-- **The overlap of two filtered states.** Let the parent Hamiltonian with the parameters `u` have
the gap `g`, and let the parameters `u'` differ from `u` by at most `h`, and only on filters that
meet at most `M` constraints. If `M (L h)² ≤ 3 g / 4`, where `L` depends only on `q₀` and `κ`, the
overlap of the two filtered states is at least `1/2`. -/
theorem half_le_overlap_of_gap {Q : CommutingFilters X S} {q₀ : ℝ} (hQ : Q.IsBounded q₀)
    (hq : q₀ ≤ 1) {P : Interaction X T} (hP : ∀ e, (P.term e).PosSemidef)
    (hP1 : ∀ e, ‖P.term e‖ ≤ 1) {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω})
    {u u' : Fin N → unitInterval} {g : ℝ} (hg : 0 < g)
    (hgap : ∀ y : EuclideanSpace ℂ (Config X), ⟪stateAt Q Ω u, y⟫_ℂ = 0 →
      g * ‖y‖ ^ 2 ≤ (⟪y, toEuclideanCLM (𝕜 := ℂ)
        ((Q.interpolate u).parent P).hamiltonian y⟫_ℂ).re)
    {h : ℝ} (h0 : 0 ≤ h) (hu : ∀ i, |(u' i : ℝ) - u i| ≤ h) {κ : ℕ}
    (hκ : ∀ e, (touching S (T e)).card ≤ κ) {F : Finset E}
    (hF : ∀ e ∉ F, ∀ i, ¬ Disjoint (S i) (T e) → u i = u' i)
    (hM : F.card * (dressingLipschitz q₀ κ * h) ^ 2 ≤ 3 / 4 * g) :
    1 / 2 ≤ ‖⟪stateAt Q Ω u', stateAt Q Ω u⟫_ℂ‖ := by
  classical
  set φ := stateAt Q Ω u
  set ψ := stateAt Q Ω u'
  have hφ : ‖φ‖ = 1 := norm_stateAt Q hΩ u
  have hψ : ‖ψ‖ = 1 := norm_stateAt Q hΩ u'
  set H := (Q.interpolate u).parent P
  have hpos := parent_positive (Q.interpolate u) P hP
  have hHφ : toEuclideanCLM (𝕜 := ℂ) H.hamiltonian φ = 0 :=
    (parent_apply_eq_zero_iff hP hker hΩ _).mpr ⟨1, (one_smul _ _).symm⟩
  have hsym : ∀ y z : EuclideanSpace ℂ (Config X), ⟪toEuclideanCLM (𝕜 := ℂ) H.hamiltonian y, z⟫_ℂ =
      ⟪y, toEuclideanCLM (𝕜 := ℂ) H.hamiltonian z⟫_ℂ :=
    isSymmetric_toEuclideanLin_iff.mpr (posSemidef_sum _ fun e _ ↦ hpos e).isHermitian
  have hφφ : ⟪φ, φ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hφ]; simp
  set c := ⟪φ, ψ⟫_ℂ
  set y := ψ - c • φ with hy
  have hy0 : ⟪φ, y⟫_ℂ = 0 := by rw [hy, inner_sub_right, inner_smul_right, hφφ, mul_one, sub_self]
  have hyn : ‖y‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
    have h1 : ‖ψ‖ ^ 2 = ‖y‖ ^ 2 + ‖c • φ‖ ^ 2 := by
      have e : ψ = y + c • φ := by rw [hy, sub_add_cancel]
      have h2 : ⟪y, c • φ⟫_ℂ = 0 := by
        rw [inner_smul_right, ← inner_conj_symm, hy0, map_zero, mul_zero]
      rw [e, norm_add_sq (𝕜 := ℂ), h2, map_zero, mul_zero, add_zero]
    rw [hψ, norm_smul, hφ] at h1
    linarith
  have hE : (⟪y, toEuclideanCLM (𝕜 := ℂ) H.hamiltonian y⟫_ℂ).re =
      (⟪ψ, toEuclideanCLM (𝕜 := ℂ) H.hamiltonian ψ⟫_ℂ).re := by
    have h1 : toEuclideanCLM (𝕜 := ℂ) H.hamiltonian y =
        toEuclideanCLM (𝕜 := ℂ) H.hamiltonian ψ := by
      rw [hy, map_sub, map_smul, hHφ, smul_zero, sub_zero]
    rw [h1, ← hsym, h1, hsym]
  have hsum : (⟪ψ, toEuclideanCLM (𝕜 := ℂ) H.hamiltonian ψ⟫_ℂ).re ≤
      F.card * (dressingLipschitz q₀ κ * h) ^ 2 := by
    rw [LocalInteraction.hamiltonian, map_sum, _root_.sum_apply, inner_sum, Complex.re_sum,
      ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_subset (Finset.subset_univ F) fun e _ he ↦ ?_]
    · exact Finset.sum_le_sum fun e _ ↦ energy_le hQ hq hP hP1 hΩ hker h0 hu (hκ e)
    · rw [Q.parent_term_congr P (hF e he), parent_term_stateAt Q hP hΩ hker u' e, inner_zero_right,
        Complex.zero_re]
  have h1 := hgap y hy0
  rw [hE, hyn] at h1
  have h2 : 1 / 4 ≤ ‖c‖ ^ 2 := by
    by_contra h3
    push Not at h3
    nlinarith
  rw [← inner_conj_symm, RCLike.norm_conj]
  change 1 / 2 ≤ ‖c‖
  nlinarith [norm_nonneg c]

/-- **Switching a block of filters.** Let the parent Hamiltonians for all values of the filters have
the gap `δ`. If `u` and `u'` differ only on filters with support in `Z`, and `Z` meets at most `M`
constraints, then `u'` is reached from `u` in `J` steps for every `J` with `J² δ ≥ 2 M L²`. -/
theorem isSwitch_block {Q : CommutingFilters X S} {q₀ : ℝ} (hQ : Q.IsBounded q₀)
    (hq : q₀ ≤ 1) {P : Interaction X T} (hP : ∀ e, (P.term e).PosSemidef)
    (hP1 : ∀ e, ‖P.term e‖ ≤ 1) {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ u, IsGapped ((Q.interpolate u).parent P).hamiltonian 0 δ) {κ : ℕ}
    (hκ : ∀ e, (touching S (T e)).card ≤ κ) {Z : Finset V} {u u' : Fin N → unitInterval}
    (hu : ∀ i, ¬ S i ⊆ Z → u i = u' i) {F : Finset E} (hF : ∀ e, ¬ Disjoint Z (T e) → e ∈ F)
    {J : ℕ} (hJ1 : 1 ≤ J) (hJ : 2 * (F.card * dressingLipschitz q₀ κ ^ 2) ≤ δ * (J : ℝ) ^ 2) :
    IsSwitch Q P Ω δ J Z u u' := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  let w : ℕ → Fin N → unitInterval := fun j i ↦
    Set.projIcc 0 1 zero_le_one ((u i : ℝ) + j / J * (u' i - u i))
  have hw : ∀ j ≤ J, ∀ i, (w j i : ℝ) = u i + j / J * (u' i - u i) := fun j hj i ↦ by
    have ht : (j : ℝ) / J ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hJ0).mpr (by exact_mod_cast hj)⟩
    have : (u i : ℝ) + j / J * (u' i - u i) ∈ Set.Icc (0 : ℝ) 1 := by
      have h1 := (u i).property
      have h2 := (u' i).property
      constructor <;> nlinarith [ht.1, ht.2, h1.1, h1.2, h2.1, h2.2]
    simp only [w, Set.projIcc_of_mem _ this]
  have hwZ : ∀ j i, ¬ S i ⊆ Z → w j i = u i := fun j i hi ↦ by
    simp only [w, hu i hi, sub_self, mul_zero, add_zero, Set.projIcc_val]
  refine ⟨w, funext fun i ↦ Subtype.ext ?_, funext fun i ↦ Subtype.ext ?_, hwZ,
    fun j _ y hy ↦ quadratic_gap_of_isGapped hP hker hΩ (hgap _) hy, fun j hj ↦ ?_⟩
  · rw [hw 0 (Nat.zero_le _)]; simp
  · rw [hw J le_rfl, div_self hJ0.ne']; ring
  · refine half_le_overlap_of_gap hQ hq hP hP1 hΩ hker hδ
      (fun y hy ↦ quadratic_gap_of_isGapped hP hker hΩ (hgap _) hy) (h := 1 / J) (by positivity)
      (fun i ↦ ?_) hκ (F := F) (fun e he i hi ↦ ?_) ?_
    · have e : (w (j + 1) i : ℝ) - w j i = (u' i - u i) * (1 / J) := by
        rw [hw _ hj, hw _ hj.le]; push_cast; ring
      rw [e, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / J by positivity)]
      refine mul_le_of_le_one_left (by positivity) (abs_le.mpr ⟨?_, ?_⟩)
      · linarith [(u i).property.2, (u' i).property.1]
      · linarith [(u i).property.1, (u' i).property.2]
    · have h1 : ¬ S i ⊆ Z := fun h2 ↦ he (hF e fun h3 ↦ hi (h3.mono_left h2))
      rw [hwZ _ i h1, hwZ _ i h1]
    · have e : (F.card : ℝ) * (dressingLipschitz q₀ κ * (1 / J)) ^ 2 =
          F.card * dressingLipschitz q₀ κ ^ 2 / (J : ℝ) ^ 2 := by field_simp
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hδ (pow_pos hJ0 2)]

end TNLean.PEPS.CommutingFilters
