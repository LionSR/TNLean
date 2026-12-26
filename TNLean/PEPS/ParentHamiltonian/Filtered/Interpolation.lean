/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.Local
public import QICLean.Analysis.Order.PosSemidefCommute
public import QICLean.Spectral.Adiabatic.CongruenceGap

/-!
# Switching on commuting filters one at a time

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570), Eqs. (8), (9) and
the paths `Q_λ(s) = (1 - s) + s Q_λ`. The filters are interpolated independently, with parameters
`u i ∈ [0, 1]`. As a function of one parameter `u n` the parent Hamiltonian has the form
`C + R D R`, where `R = ((1 - u n) + u n Qₙ)⁻¹`, and `C`, `D` do not depend on `u n`.

## Main results

* `CommutingFilters.interpolate` — the interpolated filters.
* `CommutingFilters.hamiltonian_interpolate` — the form `C + R D R`.
* `CommutingFilters.quadratic_gap_interpolate` — a gap `δ` at `u n = 0` gives the gap `q₀² δ` for
  every `u n`, the Theorem of the section on relaxing the uniform gap in the Supplemental Material.
-/

@[expose] public section

open Matrix ManyBody
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS.CommutingFilters

variable {V I E : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {S : I → Finset V} {T : E → Finset V} (Q : CommutingFilters X S)

/-- The bounds `q₀ ≤ Q_λ ≤ 1` of the filters before Eq. (3) of arXiv:1508.00570v2. -/
structure IsBounded (q₀ : ℝ) : Prop where
  pos : 0 < q₀
  le_one : ∀ i, (1 - Q.term i).PosSemidef
  ge : ∀ i, (Q.term i - (q₀ : ℂ) • 1).PosSemidef

/-- The interpolated filter `(1 - t) + t Q_i`. -/
def interpolateTerm (i : I) (t : unitInterval) : Matrix (Config X) (Config X) ℂ :=
  ((1 - (t : ℝ) : ℝ) : ℂ) • 1 + ((t : ℝ) : ℂ) • Q.term i

theorem interpolateTerm_posDef (i : I) (t : unitInterval) : (Q.interpolateTerm i t).PosDef := by
  have h0 : (0 : ℂ) ≤ ((1 - (t : ℝ) : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.mpr t.property.2
  have h1 : (0 : ℂ) ≤ ((t : ℝ) : ℂ) := by exact_mod_cast t.property.1
  rcases t.property.1.eq_or_lt with h | h
  · have ht : (t : ℝ) = 0 := h.symm
    simpa [interpolateTerm, ht] using PosDef.one
  · exact PosDef.posSemidef_add (PosSemidef.one.smul h0)
      ((Q.positive i).smul (by exact_mod_cast h))

/-- Independent interpolation of all filters between `1` and `Q`. -/
def interpolate (u : I → unitInterval) : CommutingFilters X S where
  term i := Q.interpolateTerm i (u i)
  mem i := add_mem (Subalgebra.smul_mem _ (one_mem _) _) (Subalgebra.smul_mem _ (Q.mem i) _)
  positive i := Q.interpolateTerm_posDef i (u i)
  commute i j := by
    refine Commute.add_left ((Commute.one_left _).smul_left _) (Commute.smul_left ?_ _)
    exact Commute.add_right ((Commute.one_right _).smul_right _) ((Q.commute i j).smul_right _)

theorem interpolateTerm_zero (i : I) : Q.interpolateTerm i 0 = 1 := by simp [interpolateTerm]

theorem interpolateTerm_one (i : I) : Q.interpolateTerm i 1 = Q.term i := by
  simp [interpolateTerm]

/-- Commuting filters are determined by their operators. -/
theorem ext_term {Q Q' : CommutingFilters X S} (h : ∀ i, Q.term i = Q'.term i) : Q = Q' := by
  obtain ⟨⟨t, m⟩, p, c⟩ := Q
  obtain ⟨⟨t', m'⟩, p', c'⟩ := Q'
  obtain rfl : t = t' := funext h
  rfl

theorem product_congr {Q Q' : CommutingFilters X S} {s : Finset I}
    (h : ∀ i ∈ s, Q.term i = Q'.term i) : Q.product s = Q'.product s :=
  Finset.noncommProd_congr rfl h _

theorem interpolate_one : Q.interpolate (fun _ ↦ 1) = Q := by
  refine ext_term fun i ↦ ?_
  exact Q.interpolateTerm_one i

variable [Fintype I] [DecidableEq I]

/-- The part of the dressing of a constraint that does not involve the filter `n`. -/
def rest (n : I) (t : Finset V) : Matrix (Config X) (Config X) ℂ :=
  (Q.product ((touching S t).erase n))⁻¹

omit [Fintype I] [DecidableEq I] in
private theorem commute_product {A : Matrix (Config X) (Config X) ℂ} (s : Finset I)
    (h : ∀ i ∈ s, Commute A (Q.term i)) : Commute A (Q.product s) :=
  s.noncommProd_commute Q.term _ _ h

private theorem commute_inv {A B : Matrix (Config X) (Config X) ℂ} (hB : IsUnit B)
    (h : Commute A B) : Commute A B⁻¹ := by
  obtain ⟨u, rfl⟩ := hB
  rw [← coe_units_inv]
  exact h.units_inv_right

theorem commute_rest (n : I) (t : Finset V) : Commute (Q.term n)⁻¹ (Q.rest n t) :=
  commute_inv (Q.product_unit _) (commute_inv (Q.positive n).isUnit
    (Q.commute_product _ fun i _ ↦ Q.commute n i).symm).symm

theorem dressing_of_mem {n : I} {t : Finset V} (h : n ∈ touching S t) :
    Q.dressing t = (Q.term n)⁻¹ * Q.rest n t := by
  have h1 : Q.product (touching S t) = Q.product ((touching S t).erase n) * Q.term n :=
    (Finset.noncommProd_erase_mul _ h Q.term _).symm
  rw [dressing, h1, Matrix.mul_inv_rev, rest]

theorem dressing_of_notMem {n : I} {t : Finset V} (h : n ∉ touching S t) :
    Q.dressing t = Q.rest n t := by
  rw [dressing, rest, Finset.erase_eq_of_notMem h]

theorem rest_hermitian (n : I) (t : Finset V) : (Q.rest n t).IsHermitian :=
  (Q.product_hermitian _).inv

/-- The parent term with the filter `n` removed. -/
def restTerm (P : Interaction X T) (n : I) (e : E) : Matrix (Config X) (Config X) ℂ :=
  Q.rest n (T e) * P.term e * Q.rest n (T e)

theorem restTerm_posSemidef (P : Interaction X T) (hP : ∀ e, (P.term e).PosSemidef) (n : I)
    (e : E) : (Q.restTerm P n e).PosSemidef := by
  simpa only [restTerm, (Q.rest_hermitian n (T e)).eq] using
    (hP e).conjTranspose_mul_mul_same (Q.rest n (T e))

theorem parent_term_of_mem (P : Interaction X T) {n : I} {e : E} (h : n ∈ touching S (T e)) :
    (Q.parent P).term e = (Q.term n)⁻¹ * Q.restTerm P n e * (Q.term n)⁻¹ := by
  have hc := Q.commute_rest n (T e)
  change Q.dressing (T e) * P.term e * Q.dressing (T e) = _
  rw [Q.dressing_of_mem h, restTerm]
  conv_lhs => rw [mul_assoc, hc.eq]
  rw [← hc.eq]
  simp only [mul_assoc]
  rw [hc.eq]

theorem parent_term_of_notMem (P : Interaction X T) {n : I} {e : E}
    (h : n ∉ touching S (T e)) : (Q.parent P).term e = Q.restTerm P n e := by
  change Q.dressing (T e) * P.term e * Q.dressing (T e) = _
  rw [Q.dressing_of_notMem h, restTerm]

theorem commute_restTerm (P : Interaction X T) {n : I} {e : E} (h : n ∉ touching S (T e)) :
    Commute (Q.term n)⁻¹ (Q.restTerm P n e) := by
  have h1 : Commute (Q.term n)⁻¹ (P.term e) :=
    (commute_inv (Q.positive n).isUnit (commute_of_mem_supportedOperators_of_disjoint (P.mem e)
      (Q.mem n) (Disjoint.symm (by simpa [touching] using h)))).symm
  exact ((Q.commute_rest n _).mul_right h1).mul_right (Q.commute_rest n _)

variable [Fintype E]

/-- The sum of the parent terms not involving the filter `n`. -/
def farPart (P : Interaction X T) (n : I) : Matrix (Config X) (Config X) ℂ :=
  ∑ e with n ∉ touching S (T e), Q.restTerm P n e

/-- The sum of the parent terms involving the filter `n`, with this filter removed. -/
def nearPart (P : Interaction X T) (n : I) : Matrix (Config X) (Config X) ℂ :=
  ∑ e with n ∈ touching S (T e), Q.restTerm P n e

theorem hamiltonian_eq_far_add_near (P : Interaction X T) (n : I) :
    (Q.parent P).hamiltonian =
      Q.farPart P n + (Q.term n)⁻¹ * Q.nearPart P n * (Q.term n)⁻¹ := by
  classical
  rw [LocalInteraction.hamiltonian, farPart, nearPart, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ n ∈ touching S (T e)), add_comm]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun e he ↦ Q.parent_term_of_notMem P (Finset.mem_filter.mp he).2)
    (Finset.sum_congr rfl fun e he ↦ Q.parent_term_of_mem P (Finset.mem_filter.mp he).2)

theorem rest_update (u : I → unitInterval) (n : I) (t : unitInterval) (x : Finset V) :
    (Q.interpolate (Function.update u n t)).rest n x = (Q.interpolate u).rest n x := by
  have h : (Q.interpolate (Function.update u n t)).product ((touching S x).erase n) =
      (Q.interpolate u).product ((touching S x).erase n) := by
    have h1 : ∀ i ∈ (touching S x).erase n,
        Q.interpolateTerm i (Function.update u n t i) = Q.interpolateTerm i (u i) := fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    exact product_congr (Q := Q.interpolate (Function.update u n t)) (Q' := Q.interpolate u) h1
  rw [rest, rest, h]

omit [Fintype E] in
theorem restTerm_update (P : Interaction X T) (u : I → unitInterval) (n : I) (t : unitInterval)
    (e : E) : (Q.interpolate (Function.update u n t)).restTerm P n e =
      (Q.interpolate u).restTerm P n e := by
  rw [restTerm, restTerm, rest_update]

/-- **The form `C + R D R`** of the parent Hamiltonian as a function of one parameter. -/
theorem hamiltonian_interpolate (P : Interaction X T) (u : I → unitInterval) (n : I)
    (t : unitInterval) :
    ((Q.interpolate (Function.update u n t)).parent P).hamiltonian =
      (Q.interpolate u).farPart P n +
        (Q.interpolateTerm n t)⁻¹ * (Q.interpolate u).nearPart P n * (Q.interpolateTerm n t)⁻¹ := by
  have h1 : (Q.interpolate (Function.update u n t)).term n = Q.interpolateTerm n t := by
    change Q.interpolateTerm n (Function.update u n t n) = _
    rw [Function.update_self]
  have h2 : (Q.interpolate (Function.update u n t)).farPart P n =
      (Q.interpolate u).farPart P n :=
    Finset.sum_congr rfl fun e _ ↦ Q.restTerm_update P u n t e
  have h3 : (Q.interpolate (Function.update u n t)).nearPart P n =
      (Q.interpolate u).nearPart P n :=
    Finset.sum_congr rfl fun e _ ↦ Q.restTerm_update P u n t e
  rw [hamiltonian_eq_far_add_near _ P n, h1, h2, h3]

/-! ### Norm estimates -/

omit [Fintype I] [DecidableEq I] [Fintype E] in
theorem quadratic_re {A : Matrix (Config X) (Config X) ℂ} (hA : A.PosSemidef)
    (x : EuclideanSpace ℂ (Config X)) : 0 ≤ (inner ℂ x (toEuclideanCLM (𝕜 := ℂ) A x) : ℂ).re :=
  (isPositive_toEuclideanLin_iff.mpr hA).re_inner_nonneg_right x

private theorem inner_self_ofReal {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (x : W) : (inner ℂ x x : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

omit [Fintype I] [DecidableEq I] [Fintype E] in
/-- An operator `T ≥ q > 0` has an inverse of norm at most `1/q`. -/
private theorem norm_inv_le {A : Matrix (Config X) (Config X) ℂ} (hA : A.PosDef) {q : ℝ}
    (hq : 0 < q) (h : (A - (q : ℂ) • 1).PosSemidef) : ‖A⁻¹‖ ≤ q⁻¹ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  set x := toEuclideanCLM (𝕜 := ℂ) A⁻¹ y with hx
  have h1 : toEuclideanCLM (𝕜 := ℂ) A x = y := by
    rw [hx, ← mul_apply_eq_comp, ← map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
      hA.isUnit), map_one, one_apply_eq_self]
  have h2 := Adiabatic.norm_ge_of_quadratic_gap (H := toEuclideanCLM (𝕜 := ℂ) A) (Δ := q) (x := x)
    (by
      have h3 := quadratic_re h x
      rw [map_sub, map_smul, map_one, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right,
        inner_smul_right, inner_self_ofReal, Complex.sub_re, Complex.re_ofReal_mul,
        Complex.ofReal_re] at h3
      linarith)
  rw [h1] at h2
  rw [inv_mul_eq_div, le_div_iff₀ hq]; linarith

variable {q₀ : ℝ}

omit [Fintype I] [DecidableEq I] [Fintype E] in
theorem IsBounded.interpolate {Q : CommutingFilters X S} (h : Q.IsBounded q₀) (hq : q₀ ≤ 1)
    (u : I → unitInterval) : (Q.interpolate u).IsBounded q₀ := by
  have h0 (i : I) : (0 : ℂ) ≤ ((1 - (u i : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast sub_nonneg.mpr (u i).property.2
  have h1 (i : I) : (0 : ℂ) ≤ ((u i : ℝ) : ℂ) := by exact_mod_cast (u i).property.1
  refine ⟨h.pos, fun i ↦ ?_, fun i ↦ ?_⟩
  · have := (h.le_one i).smul (h1 i)
    convert this using 1
    change 1 - Q.interpolateTerm i (u i) = _
    rw [interpolateTerm]; push_cast; module
  · have h2 : (((1 - q₀ : ℝ) : ℂ) • (1 : Matrix (Config X) (Config X) ℂ)).PosSemidef :=
      PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr hq)
    have := (h2.smul (h0 i)).add ((h.ge i).smul (h1 i))
    convert this using 1
    change Q.interpolateTerm i (u i) - _ = _
    rw [interpolateTerm]; push_cast; module

omit [Fintype I] [DecidableEq I] [Fintype E] in
theorem IsBounded.norm_inv_term_le {Q : CommutingFilters X S} (h : Q.IsBounded q₀) (i : I) :
    ‖(Q.term i)⁻¹‖ ≤ q₀⁻¹ :=
  norm_inv_le (Q.positive i) h.pos (h.ge i)

omit [Fintype I] [DecidableEq I] [Fintype E] in
theorem IsBounded.norm_inv_product_le {Q : CommutingFilters X S} (h : Q.IsBounded q₀)
    (s : Finset I) : ‖(Q.product s)⁻¹‖ ≤ q₀⁻¹ ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : Q.product ∅ = 1 := Finset.noncommProd_empty _ _
    rw [this, inv_one, Finset.card_empty, pow_zero]
    rw [← l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  | insert i s hi ih =>
    have : Q.product (insert i s) = Q.term i * Q.product s :=
      Finset.noncommProd_insert_of_notMem _ _ _ _ hi
    rw [this, Matrix.mul_inv_rev, Finset.card_insert_of_notMem hi, pow_succ]
    have := h.pos
    exact (norm_mul_le _ _).trans (by gcongr; exact h.norm_inv_term_le i)

/-! ### The gap along the path -/

omit [Fintype E] [DecidableEq I] in
theorem touching_commute (n : I) (e : E) (P : Interaction X T) (h : n ∉ touching S (T e)) :
    Commute (Q.term n) (P.term e) :=
  (commute_of_mem_supportedOperators_of_disjoint (P.mem e) (Q.mem n)
    (Disjoint.symm (by simpa [touching] using h))).symm

theorem farPart_posSemidef (P : Interaction X T) (hP : ∀ e, (P.term e).PosSemidef) (n : I) :
    (Q.farPart P n).PosSemidef :=
  posSemidef_sum _ fun e _ ↦ Q.restTerm_posSemidef P hP n e

theorem nearPart_posSemidef (P : Interaction X T) (hP : ∀ e, (P.term e).PosSemidef) (n : I) :
    (Q.nearPart P n).PosSemidef :=
  posSemidef_sum _ fun e _ ↦ Q.restTerm_posSemidef P hP n e

theorem commute_farPart (P : Interaction X T) (n : I) :
    Commute (Q.term n) (Q.farPart P n) := by
  refine Commute.sum_right _ _ _ fun e he ↦ ?_
  have h1 : Commute (Q.term n) (Q.rest n (T e)) :=
    commute_inv (Q.product_unit _) (Q.commute_product _ fun i _ ↦ Q.commute n i)
  exact (h1.mul_right (Q.touching_commute n e P (Finset.mem_filter.mp he).2)).mul_right h1

/-- The parts of the Hamiltonian not involving `u n` commute with the interpolated filter `n`. -/
theorem commute_interpolateTerm_farPart (P : Interaction X T) (u : I → unitInterval) (n : I)
    (t : unitInterval) :
    Commute (Q.interpolateTerm n t) ((Q.interpolate u).farPart P n) := by
  have h := (Q.interpolate (Function.update u n t)).commute_farPart P n
  have h1 : (Q.interpolate (Function.update u n t)).term n = Q.interpolateTerm n t := by
    change Q.interpolateTerm n (Function.update u n t n) = _
    rw [Function.update_self]
  have h2 : (Q.interpolate (Function.update u n t)).farPart P n =
      (Q.interpolate u).farPart P n :=
    Finset.sum_congr rfl fun e _ ↦ Q.restTerm_update P u n t e
  rwa [h1, h2] at h

private theorem norm_le_apply_of_one_le {R : Matrix (Config X) (Config X) ℂ}
    (h : (R - 1).PosSemidef) (y : EuclideanSpace ℂ (Config X)) :
    ‖y‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) R y‖ := by
  have h3 := quadratic_re h y
  rw [map_sub, map_one, sub_apply, one_apply_eq_self, inner_sub_right,
    inner_self_ofReal, Complex.sub_re, Complex.ofReal_re] at h3
  simpa using Adiabatic.norm_ge_of_quadratic_gap (H := toEuclideanCLM (𝕜 := ℂ) R) (Δ := 1)
    (x := y) (by linarith)

/-- **The gap at one end bounds the gap along the path**, arXiv:1508.00570v2, Supplemental
Material, section "Relaxations on the assumption of a uniform gap along the path". If the parent
Hamiltonian with `u n = 0` has the one-dimensional kernel `ℂ v₀` and gap `δ`, then for every value
of `u n` it has a one-dimensional kernel and gap `q₀² δ`. -/
theorem quadratic_gap_interpolate {Q : CommutingFilters X S} (hQ : Q.IsBounded q₀) (hq : q₀ ≤ 1)
    (P : Interaction X T) (hP : ∀ e, (P.term e).PosSemidef) (u : I → unitInterval) (n : I) {δ : ℝ}
    (hδ : 0 ≤ δ) {v₀ : EuclideanSpace ℂ (Config X)} (hv₀ : ‖v₀‖ = 1)
    (hker : toEuclideanCLM (𝕜 := ℂ)
      ((Q.interpolate (Function.update u n 0)).parent P).hamiltonian v₀ = 0)
    (hgap : ∀ y, inner ℂ v₀ y = 0 → δ * ‖y‖ ^ 2 ≤ (inner ℂ y (toEuclideanCLM (𝕜 := ℂ)
      ((Q.interpolate (Function.update u n 0)).parent P).hamiltonian y) : ℂ).re)
    (t : unitInterval) :
    ∃ w : EuclideanSpace ℂ (Config X), ‖w‖ = 1 ∧ toEuclideanCLM (𝕜 := ℂ)
      ((Q.interpolate (Function.update u n t)).parent P).hamiltonian w = 0 ∧
      ∀ y, inner ℂ w y = 0 → q₀ ^ 2 * δ * ‖y‖ ^ 2 ≤ (inner ℂ y (toEuclideanCLM (𝕜 := ℂ)
        ((Q.interpolate (Function.update u n t)).parent P).hamiltonian y) : ℂ).re := by
  rw [Q.hamiltonian_interpolate] at hker
  simp only [Q.hamiltonian_interpolate, Q.interpolateTerm_zero, inv_one, one_mul, mul_one]
    at hker hgap ⊢
  set A := Q.interpolateTerm n t with hA
  set C := (Q.interpolate u).farPart P n
  set D := (Q.interpolate u).nearPart P n
  set R := A⁻¹
  have hq0 := hQ.pos
  have hApos : A.PosDef := Q.interpolateTerm_posDef n t
  have hRpos : R.PosDef := hApos.inv
  have hdet := (isUnit_iff_isUnit_det _).mp hApos.isUnit
  have hRA : R * A = 1 := nonsing_inv_mul _ hdet
  have hAR : A * R = 1 := mul_nonsing_inv _ hdet
  have hbd := hQ.interpolate hq (fun _ ↦ t)
  have hA1 : (1 - A).PosSemidef := hbd.le_one n
  have hAq : (A - (q₀ : ℂ) • 1).PosSemidef := hbd.ge n
  have hC := (Q.interpolate u).farPart_posSemidef P hP n
  have hD := (Q.interpolate u).nearPart_posSemidef P hP n
  have hAC : Commute A C := Q.commute_interpolateTerm_farPart P u n t
  have hRC : Commute R C := (commute_inv hApos.isUnit hAC.symm).symm
  have hRA' : Commute R A := hRA.trans hAR.symm
  -- `R ≥ 1` and `q₀ R ≤ 1`
  have hR1 : (R - 1).PosSemidef := by
    have := hRpos.posSemidef.mul_of_commute hA1
      ((Commute.one_right R).sub_right hRA').eq
    rwa [mul_sub, mul_one, hRA] at this
  have hRq : (1 - (q₀ : ℂ) • R).PosSemidef := by
    have := hRpos.posSemidef.mul_of_commute hAq
      (hRA'.sub_right ((Commute.one_right R).smul_right _)).eq
    rwa [mul_sub, mul_smul_comm, mul_one, hRA] at this
  have hsymR : ∀ {B : Matrix (Config X) (Config X) ℂ}, B.PosSemidef →
      (toEuclideanCLM (𝕜 := ℂ) B : EuclideanSpace ℂ (Config X) →ₗ[ℂ] _).IsSymmetric :=
    fun hB ↦ isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
  -- the operator inequality
  have hineq : (C + R * D * R - ((q₀ ^ 2 : ℝ) : ℂ) • (R * (C + D) * R)).PosSemidef := by
    have h1 : (C * ((1 - (q₀ : ℂ) • R) * (1 + (q₀ : ℂ) • R))).PosSemidef := by
      have hc1 : Commute (1 - (q₀ : ℂ) • R) (1 + (q₀ : ℂ) • R) :=
        ((Commute.one_left _).sub_left ((Commute.one_right R).add_right
          ((Commute.refl R).smul_right _) |>.smul_left _))
      have h2 : (1 + (q₀ : ℂ) • R).PosSemidef :=
        PosSemidef.one.add (hRpos.posSemidef.smul (by exact_mod_cast hq0.le))
      refine hC.mul_of_commute (hRq.mul_of_commute h2 hc1.eq) ?_
      exact (((Commute.one_right C).sub_right (hRC.symm.smul_right _)).mul_right
        ((Commute.one_right C).add_right (hRC.symm.smul_right _))).eq
    have h2 : (((1 - q₀ ^ 2 : ℝ) : ℂ) • (R * D * R)).PosSemidef := by
      have h3 : (R * D * R).PosSemidef := by
        simpa only [hRpos.isHermitian.eq] using hD.conjTranspose_mul_mul_same R
      exact h3.smul (by exact_mod_cast sub_nonneg.mpr (pow_le_one₀ hq0.le hq))
    convert h1.add h2 using 1
    have h4 : R * C * R = C * (R * R) := by rw [hRC.eq, mul_assoc]
    rw [mul_add, add_mul, h4]
    push_cast
    simp only [mul_add, mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
      smul_add, sub_smul, one_smul]
    module
  -- the kernel vector
  have hzero : toEuclideanCLM (𝕜 := ℂ) C v₀ = 0 ∧ toEuclideanCLM (𝕜 := ℂ) D v₀ = 0 := by
    have h1 : (C + D) *ᵥ v₀.ofLp = 0 := congrArg WithLp.ofLp hker
    have hsum : star v₀.ofLp ⬝ᵥ (C *ᵥ v₀.ofLp) + star v₀.ofLp ⬝ᵥ (D *ᵥ v₀.ofLp) = 0 := by
      rw [← dotProduct_add, ← add_mulVec, h1, dotProduct_zero]
    have h3 := hC.dotProduct_mulVec_nonneg v₀.ofLp
    have h4 := hD.dotProduct_mulVec_nonneg v₀.ofLp
    have h5 := (add_eq_zero_iff_of_nonneg h3 h4).mp hsum
    exact ⟨congrArg (WithLp.toLp 2) (hC.dotProduct_mulVec_zero_iff.mp h5.1),
      congrArg (WithLp.toLp 2) (hD.dotProduct_mulVec_zero_iff.mp h5.2)⟩
  set w := toEuclideanCLM (𝕜 := ℂ) A v₀ with hw
  have hRw : toEuclideanCLM (𝕜 := ℂ) R w = v₀ := by
    rw [hw, ← mul_apply_eq_comp, ← map_mul, hRA, map_one, one_apply_eq_self]
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, map_zero] at hRw
    rw [← hRw, norm_zero] at hv₀
    exact zero_ne_one hv₀
  have hHw : toEuclideanCLM (𝕜 := ℂ) (C + R * D * R) w = 0 := by
    have h1 : toEuclideanCLM (𝕜 := ℂ) C w = 0 := by
      rw [hw, ← mul_apply_eq_comp, ← map_mul, ← hAC.eq, map_mul, mul_apply_eq_comp, hzero.1,
        map_zero]
    rw [map_add, add_apply, h1, zero_add, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      hRw, hzero.2, map_zero]
  refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, ?_, ?_, fun y hy ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  · rw [map_smul, hHw, smul_zero]
  · have hwy : inner ℂ w y = 0 := by
      rw [inner_smul_left, mul_eq_zero] at hy
      refine hy.resolve_left ?_
      simpa using hw0
    refine Adiabatic.gap_of_expanding_congruence (H₀ := toEuclideanCLM (𝕜 := ℂ) (C + D))
      (R := toEuclideanCLM (𝕜 := ℂ) R) hδ (hsymR (hC.add hD)) hv₀ hker hgap
      (norm_le_apply_of_one_le hR1) hRw (fun x ↦ ?_) hwy
    have h1 := quadratic_re hineq x
    rw [map_sub, map_smul, sub_apply, smul_apply, inner_sub_right, inner_smul_right,
      Complex.sub_re, Complex.re_ofReal_mul] at h1
    have h2 : (inner ℂ x (toEuclideanCLM (𝕜 := ℂ) (R * (C + D) * R) x) : ℂ) =
        inner ℂ (toEuclideanCLM (𝕜 := ℂ) R x)
          (toEuclideanCLM (𝕜 := ℂ) (C + D) (toEuclideanCLM (𝕜 := ℂ) R x)) := by
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
      exact (hsymR hRpos.posSemidef x _).symm
    rw [h2] at h1
    linarith

end TNLean.PEPS.CommutingFilters
