/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.HighTemperature.Gap
public import TNLean.PEPS.ParentHamiltonian.Filtered.CircuitGibbs
import QICLean.Algebra.Matrix.MatrixAux
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Gibbs states of commuting Hamiltonians at high temperature

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570), main text, footnote
on thermal states: there is a constant `β_c` such that the uniform gap condition holds for
`β < β_c`. The bounds on the number of gates and on the depth then hold without a gap hypothesis.

For commuting terms the factors of `e^{tH}` that do not touch a constraint cancel in the parent
terms `e^{tH} P e^{-2tH} P e^{tH}` of the Supplemental Material, eq. `eq:Gnl`, and also constant
shifts of the terms cancel. Since the filters are contractions, the result is at most the parent
term of Eq. (6), with the same kernel. The gap `1/2` of the former Hamiltonian at high temperature
is therefore a gap of the latter.

## Main results

* `CommutingFilters.isGapped_parent_of_exp` — comparison of the two parent Hamiltonians.
* `CommutingFilters.exists_isGapped_of_isBounded` — for filters near the identity the gap `1/2`
  holds for all values of the filters.
* `Gibbs.exists_isGapped` — the same at high temperature.
* `Gibbs.exists_preparation_highTemperature` — Eqs. (1), (2), (4) without a gap hypothesis.
-/

@[expose] public section

open Matrix ManyBody NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS

namespace CommutingFilters

variable {V E I : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {S : I → Finset V} {T : E → Finset V}

/-- Subproducts of contractions are contractions. -/
theorem norm_product_le_one (Q : CommutingFilters X S) (h : ∀ i, Q.term i ≤ 1) (s : Finset I) :
    ‖Q.product s‖ ≤ 1 := by
  refine Finset.noncommProd_induction _ Q.term _ (‖·‖ ≤ 1)
    (fun A B hA hB ↦ (norm_mul_le A B).trans ((mul_le_of_le_one_left (norm_nonneg _) hA).trans hB))
    (IsStarProjection.norm_le (.one _)) fun i _ ↦ ?_
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (Q.positive i).posSemidef.nonneg).mpr (h i)

variable {Q : CommutingFilters X S} {Φ : Interaction X S} {c : I → ℝ} {t : ℝ}
  (hQ : ∀ i, Q.term i = exp ((-t) • (Φ.term i + c i • 1)))
  (hc : ∀ i j, Commute (Φ.term i) (Φ.term j))
include hQ hc

theorem product_eq_exp (s : Finset I) :
    Q.product s = exp ((-t) • (∑ i ∈ s, Φ.term i + (∑ i ∈ s, c i) • 1)) := by
  have hc' : ∀ i j, Commute ((-t) • (Φ.term i + c i • 1)) ((-t) • (Φ.term j + c j • 1)) :=
    fun i j ↦ (((hc i j).add_right ((Commute.one_right _).smul_right _)).add_left
      ((Commute.one_left _).smul_left _)).smul_left _ |>.smul_right _
  rw [Finset.sum_smul, ← Finset.sum_add_distrib, Finset.smul_sum,
    Matrix.exp_sum_of_commute s _ fun i _ j _ _ ↦ hc' i j]
  exact Finset.noncommProd_congr rfl (fun i _ ↦ hQ i) _

variable [Fintype I]

/-- The parent term of eq. `eq:Gnl` in terms of the filters that touch the constraint. -/
theorem parentTerm_eq (P : Interaction X T) (e : E) :
    HighTemperature.parentTerm Φ P t e = Q.dressing (T e) * P.term e *
      (Q.product (touching S (T e)) * Q.product (touching S (T e))) *
        P.term e * Q.dressing (T e) := by
  classical
  set s := touching S (T e)
  set K := ∑ i ∈ s, Φ.term i with hK
  set L := ∑ i ∈ sᶜ, Φ.term i
  set a := ∑ i ∈ s, c i
  have hR : Q.product s = exp ((-t) • (K + a • 1)) := product_eq_exp hQ hc s
  have hD : Q.dressing (T e) = exp (t • (K + a • 1)) := by
    rw [dressing, hR, ← Matrix.exp_neg, neg_smul, neg_neg]
  have hRR : exp ((-t) • (K + a • 1)) * exp ((-t) • (K + a • 1)) =
      exp ((-(2 * t)) • (K + a • 1)) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    congr 2; ring
  have h1 : HighTemperature.sandwich t (P.term e) (K + a • 1) =
      HighTemperature.sandwich t (P.term e) K :=
    HighTemperature.sandwich_add_of_commute t ((Commute.one_left _).smul_left _)
      ((Commute.one_left _).smul_left _)
  have h2 : HighTemperature.sandwich t (P.term e) (K + L) =
      HighTemperature.sandwich t (P.term e) K := by
    refine HighTemperature.sandwich_add_of_commute t
      (Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦ hc i j)
      (Commute.sum_left _ _ _ fun i hi ↦
        commute_of_mem_supportedOperators_of_disjoint (Φ.mem i) (P.mem e) ?_)
    simpa [s, touching] using hi
  have h3 : HighTemperature.parentTerm Φ P t e = HighTemperature.sandwich t (P.term e) (K + L) := by
    change HighTemperature.sandwich t (P.term e) (∑ i, Φ.term i) = _
    rw [Finset.sum_add_sum_compl]
  rw [h3, h2, ← h1, hR, hRR, hD]
  rfl

/-- **Comparison of the parent Hamiltonians.** A gap of the Hamiltonian of eq. `eq:Gnl` of
arXiv:1508.00570v2 is a gap of the parent Hamiltonian of Eq. (5) if the filters are contractions. -/
theorem isGapped_parent_of_exp [Fintype E] {P : Interaction X T}
    (hP : ∀ e, IsStarProjection (P.term e)) (hQ1 : ∀ i, Q.term i ≤ 1) {δ : ℝ}
    (h : IsGapped (HighTemperature.parentHamiltonian Φ P t) 0 δ) :
    IsGapped (Q.parent P).hamiltonian 0 δ := by
  have hPpos : ∀ e, (P.term e).PosSemidef := fun e ↦ (hP e).nonneg.posSemidef
  have hRh : ∀ s, (Q.product s).IsHermitian := Q.product_hermitian
  have hDh : ∀ e, (Q.dressing (T e)).IsHermitian := fun e ↦ (hRh _).inv
  have hterm : ∀ e, HighTemperature.parentTerm Φ P t e =
      (Q.product (touching S (T e)) * (P.term e * Q.dressing (T e)))ᴴ *
        (Q.product (touching S (T e)) * (P.term e * Q.dressing (T e))) := fun e ↦ by
    rw [parentTerm_eq hQ hc, conjTranspose_mul, conjTranspose_mul, (hRh _).eq, (hDh e).eq,
      (hPpos e).isHermitian.eq]
    simp only [Matrix.mul_assoc]
  have hApos : ∀ e, (HighTemperature.parentTerm Φ P t e).PosSemidef := fun e ↦ by
    rw [hterm]; exact posSemidef_conjTranspose_mul_self _
  have hle : HighTemperature.parentHamiltonian Φ P t ≤ (Q.parent P).hamiltonian := by
    refine Finset.sum_le_sum fun e _ ↦ Matrix.le_iff.mpr ?_
    set R := Q.product (touching S (T e))
    have h1 : R * R ≤ 1 := by
      have h2 := CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := R)
      rw [star_eq_conjTranspose, (hRh _).eq, Algebra.algebraMap_eq_smul_one] at h2
      refine h2.trans ?_
      have h3 : ‖R‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (Q.norm_product_le_one hQ1 _)
      calc _ ≤ (1 : ℝ) • (1 : Matrix (Config X) (Config X) ℂ) :=
            smul_le_smul_of_nonneg_right h3 zero_le_one
        _ = 1 := one_smul _ _
    have h2 := (Matrix.le_iff.mp h1).conjTranspose_mul_mul_same (P.term e * Q.dressing (T e))
    convert h2 using 1
    rw [parentTerm_eq hQ hc, conjTranspose_mul, (hDh e).eq, (hPpos e).isHermitian.eq]
    change Q.dressing (T e) * P.term e * Q.dressing (T e) - _ = _
    rw [mul_sub, sub_mul, mul_one, ← Matrix.mul_assoc _ (P.term e) (Q.dressing (T e)),
      Matrix.mul_assoc (Q.dressing (T e)) (P.term e) (P.term e), (hP e).isIdempotentElem.eq]
    simp only [Matrix.mul_assoc]
    rfl
  have hA : (HighTemperature.parentHamiltonian Φ P t).PosSemidef :=
    posSemidef_sum _ fun e _ ↦ hApos e
  have hker : groundSpace (HighTemperature.parentHamiltonian Φ P t) 0 ≤
      groundSpace (Q.parent P).hamiltonian 0 := by
    intro x hx
    rw [mem_groundSpace_iff_mulVec, Complex.ofReal_zero, zero_smul] at hx ⊢
    rw [Interaction.hamiltonian_mulVec_eq_zero_iff (Q.parent_positive P hPpos)]
    intro e
    have h1 := PosSemidef.mulVec_eq_zero_of_sum_mulVec_eq_zero_of_mem
      (fun e _ ↦ hApos e) hx (Finset.mem_univ e)
    rw [hterm, conjTranspose_mul_self_mulVec_eq_zero, ← mulVec_mulVec] at h1
    have h2 := mulVec_injective_iff_isUnit.mpr (Q.product_unit (touching S (T e)))
      (h1.trans (mulVec_zero _).symm)
    change (Q.dressing (T e) * P.term e * Q.dressing (T e)) *ᵥ _ = 0
    rw [Matrix.mul_assoc, ← mulVec_mulVec, h2, mulVec_zero]
  exact h.of_le hA hle hker

end CommutingFilters

namespace CommutingFilters

section Logarithm

variable {V I : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {S : I → Finset V}

/-- The terms `-(1/t) log Q_i - 1`, for which `Q_i = exp(-t (h_i + 1))`. -/
def logTerms (Q : CommutingFilters X S) (t : ℝ) : Interaction X S where
  term i := cfc (fun x : ℝ ↦ -(1 / t) * Real.log x - 1) (Q.term i)
  mem i := cfc_mem_supportedOperators _ (Q.mem i)

variable {Q : CommutingFilters X S} {t : ℝ}

private theorem bounds_of_mem_spectrum (ht : 0 ≤ t) (hQ : Q.IsBounded (Real.exp (-(2 * t)))) (i : I)
    {x : ℝ} (hx : x ∈ spectrum ℝ (Q.term i)) :
    0 < x ∧ 0 ≤ -(1 / t) * Real.log x ∧ -(1 / t) * Real.log x ≤ 2 ∧
      Real.exp (-t * (-(1 / t) * Real.log x - 1 + 1)) = x := by
  have hsa : IsSelfAdjoint (Q.term i) := (Q.positive i).isHermitian
  have h1 : x ≤ 1 := by
    refine (le_algebraMap_iff_spectrum_le (r := (1 : ℝ)) (a := Q.term i)).mp ?_ x hx
    rw [map_one]; exact Matrix.le_iff.mpr (hQ.le_one i)
  have h2 : Real.exp (-(2 * t)) ≤ x := by
    refine (algebraMap_le_iff_le_spectrum (r := Real.exp (-(2 * t))) (a := Q.term i)).mp ?_ x hx
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
    exact Matrix.le_iff.mpr (hQ.ge i)
  have hx0 : 0 < x := (Real.exp_pos _).trans_le h2
  have h3 : -(2 * t) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr h2
  have h4 : Real.log x ≤ 0 := Real.log_nonpos hx0.le h1
  rcases ht.eq_or_lt with h | h
  · have h5 : x = 1 := le_antisymm h1 (by simpa [← h] using h2)
    subst h5; simp [← h]
  · refine ⟨hx0, ?_, ?_, ?_⟩
    · rw [neg_mul]; exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) h4)
    · rw [neg_mul, ← mul_neg, one_div, inv_mul_le_iff₀ h]; linarith
    · have e : -t * (-(1 / t) * Real.log x - 1 + 1) = Real.log x := by field_simp; ring
      rw [e, Real.exp_log hx0]

theorem term_eq_exp_logTerms (ht : 0 ≤ t) (hQ : Q.IsBounded (Real.exp (-(2 * t)))) (i : I) :
    Q.term i = exp ((-t) • ((Q.logTerms t).term i + (1 : ℝ) • 1)) := by
  have hsa : IsSelfAdjoint (Q.term i) := (Q.positive i).isHermitian
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ (Q.term i)) := fun f ↦
    (Matrix.finite_real_spectrum (A := Q.term i)).continuousOn f
  have h1 : (-t) • ((Q.logTerms t).term i + (1 : ℝ) • 1) =
      cfc (fun x : ℝ ↦ -t * (-(1 / t) * Real.log x - 1 + 1)) (Q.term i) := by
    rw [cfc_const_mul _ _ _ (hc _), cfc_add_const _ _ _ (hc _), Algebra.algebraMap_eq_smul_one]
    rfl
  rw [h1, ← CFC.real_exp_eq_normedSpace_exp (cfc_predicate _ _),
    ← cfc_comp' Real.exp _ _ (Real.continuous_exp.continuousOn) (hc _)]
  conv_lhs => rw [← cfc_id' ℝ (Q.term i)]
  exact cfc_congr fun x hx ↦ (bounds_of_mem_spectrum ht hQ i hx).2.2.2.symm

theorem logTerms_norm_le (ht : 0 ≤ t) (hQ : Q.IsBounded (Real.exp (-(2 * t)))) (i : I) :
    ‖(Q.logTerms t).term i‖ ≤ 1 := by
  refine norm_cfc_le zero_le_one fun x hx ↦ ?_
  obtain ⟨-, h1, h2, -⟩ := bounds_of_mem_spectrum ht hQ i hx
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

end Logarithm

open Bell

variable {E : Type} [Fintype E] [DecidableEq E] {d N : ℕ} {S : Fin N → Finset ((E × Bool) ⊕ Empty)}

/-- In a bounded geometry the overlap graph of the supports of filters and constraints has bounded
degree. -/
private theorem degree_le {G : SimpleGraph ((E × Bool) ⊕ Empty)} {κ D : ℕ}
    (hG : BoundedGeometry G S (pair Empty) κ)
    (hG' : PolynomialGeometry G S κ D) (z : Fin N ⊕ E) :
    (HighTemperature.graph S (pair Empty)).degree z ≤
      κ * κ + κ := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases z with i | e
  · have h : (HighTemperature.graph S
        (pair Empty)).neighborFinset (.inl i) ⊆
        (((S i).biUnion fun v ↦
          Finset.univ.filter fun j ↦ v ∈ S j).map .inl) ∪
        ((Finset.univ.filter fun e ↦ i ∈ touching S
          (pair Empty e)).map .inr) := by
      intro z hz
      obtain ⟨-, v, hv⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
      rw [Finset.mem_inter] at hv
      rw [Finset.mem_union]
      rcases z with j | e
      · exact .inl (Finset.mem_map_of_mem _ (Finset.mem_biUnion.mpr
          ⟨v, hv.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩⟩))
      · refine .inr (Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ⟨v, hv⟩⟩
    refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_map, Finset.card_map]
    refine Nat.add_le_add ((Finset.card_biUnion_le_card_mul _ _ κ fun v _ ↦
      hG'.card_filters v).trans (Nat.mul_le_mul_right _ (hG'.card_support i))) ?_
    exact hG.card_touched i
  · have h : (HighTemperature.graph S
        (pair Empty)).neighborFinset (.inr e) ⊆
        (touching S (pair Empty e)).map .inl := by
      intro z hz
      obtain ⟨hne, v, hv⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
      rw [Finset.mem_inter] at hv
      rcases z with j | f
      · exact Finset.mem_map_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ⟨v, hv.2, hv.1⟩⟩)
      · exact absurd hv.2 (Finset.disjoint_left.mp
          (pair_disjoint (U := Empty) fun h ↦ hne (congrArg _ h)) hv.1)
    refine (Finset.card_le_card h).trans ?_
    rw [Finset.card_map]
    exact (hG.card_touching e).trans (Nat.le_add_left _ _)

theorem IsBounded.of_le {V I : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {S : I → Finset V} {Q : CommutingFilters X S}
    {q₀ q₁ : ℝ} (hQ : Q.IsBounded q₀) (h0 : 0 < q₁) (h : q₁ ≤ q₀) : Q.IsBounded q₁ where
  pos := h0
  le_one := hQ.le_one
  ge i := by
    have h1 : (((q₀ - q₁ : ℝ) : ℂ) • (1 : Matrix (Config X) (Config X) ℂ)).PosSemidef :=
      PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr h)
    convert (hQ.ge i).add h1 using 1
    push_cast; module

/-- **The gap of filters near the identity.** There is a bound `q₁ < 1` that depends only on the
geometry, such that the parent Hamiltonians of commuting filters `q₁ ≤ Q_i ≤ 1` on Bell pairs, for
all values of the filters between `1` and `Q_i`, have the gap `1/2`. This contains the statement on
high temperatures in arXiv:1508.00570v2, footnote on thermal states. -/
theorem exists_isGapped_of_isBounded (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ q₁ : ℝ, 0 < q₁ ∧ q₁ < 1 ∧
    ∀ {E : Type} [Fintype E] [DecidableEq E] {N : ℕ} {S : Fin N → Finset ((E × Bool) ⊕ Empty)}
      (G : SimpleGraph ((E × Bool) ⊕ Empty)) (_ : BoundedGeometry G S (pair Empty) κ)
      (_ : PolynomialGeometry G S κ D)
      (Q : CommutingFilters (fun _ : (E × Bool) ⊕ Empty ↦ Fin d) S) (_ : Q.IsBounded q₁)
      (u : Fin N → unitInterval),
      IsGapped ((Q.interpolate u).parent (constraints E Empty d)).hamiltonian 0 (1 / 2) := by
  obtain ⟨t₀, ht₀, h⟩ := HighTemperature.exists_isGapped_parentHamiltonian (κ * κ + κ)
  have hq1 : Real.exp (-(2 * t₀)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨Real.exp (-(2 * t₀)), Real.exp_pos _, hq1, ?_⟩
  intro E _ _ N S G hG hG' Q hQ u
  have hQu := hQ.interpolate hq1.le u
  have hterm := term_eq_exp_logTerms ht₀.le hQu
  refine isGapped_parent_of_exp hterm (fun i j ↦ ?_)
    constraints_isStarProjection (fun i ↦ Matrix.le_iff.mpr (hQu.le_one i))
    (h ((Q.interpolate u).logTerms t₀) (constraints E Empty d) (fun i ↦ cfc_predicate _ _)
      (logTerms_norm_le ht₀.le hQu) constraints_isStarProjection (fun e f hef ↦ pair_disjoint hef)
      (degree_le hG hG') ?_ ht₀.le le_rfl)
  · exact (((Q.interpolate u).commute i j).cfc_real _).symm.cfc_real _ |>.symm
  · have h1 := (bell_isGapped_unfiltered Q).1
    have h2 : ((Q.interpolate (prefixStage N 0)).parent (constraints E Empty d)).hamiltonian =
        (constraints E Empty d).hamiltonian :=
      Finset.sum_congr rfl fun e _ ↦ parent_prefixStage_zero _ _ e
    rwa [h2] at h1

end CommutingFilters

namespace Gibbs

open TNLean.PEPS.Bell TNLean.PEPS.CommutingFilters

/-- **The uniform gap at high temperature**, arXiv:1508.00570v2, footnote on thermal states. For
commuting terms of norm at most `1` and bounded geometry the parent Hamiltonians for all values of
the filters have the gap `1/2` if `β` is below a constant that depends only on the geometry. -/
theorem exists_isGapped (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} {S : Fin N → Finset V}
      (G : SimpleGraph ((V × Bool) ⊕ Empty))
      (_ : BoundedGeometry G (fun i ↦ (S i).map (systemSite V)) (pair Empty) κ)
      (_ : PolynomialGeometry G (fun i ↦ (S i).map (systemSite V)) κ D)
      (Φ : Interaction (fun _ : V ↦ Fin d) S) (hΦ : ∀ i, (Φ.term i).IsHermitian)
      (_ : ∀ i, ‖Φ.term i‖ ≤ 1) (hc : ∀ i j, Commute (Φ.term i) (Φ.term j))
      {β : ℝ} (_ : 0 ≤ β) (_ : β ≤ β₀) (u : Fin N → unitInterval),
      IsGapped (((filters β Φ hΦ hc).interpolate u).parent
        (constraints V Empty d)).hamiltonian 0 (1 / 2) := by
  obtain ⟨q₁, hq₁, hq₁1, h⟩ := exists_isGapped_of_isBounded κ D (d := d)
  refine ⟨-Real.log q₁, neg_pos.mpr (Real.log_neg hq₁ hq₁1), ?_⟩
  intro V _ _ N S G hG hG' Φ hΦ hΦ1 hc β hβ hβ0 u
  refine h G hG hG' _ ((filters_isBounded hΦ hc hβ hΦ1).of_le hq₁ ?_) u
  rw [← Real.log_le_iff_le_exp hq₁]; linarith

/-- **Preparation of Gibbs states at high temperature**, Eqs. (1), (2), (4) and the footnote on
thermal states of arXiv:1508.00570v2. If `β` is below a constant that depends only on the geometry,
a purification of the Gibbs state of `N` commuting terms of norm at most `1` is prepared within the
error `ε` with `O(N polylog(N/ε))` gates and depth `O(polylog(N/ε))`. -/
theorem exists_preparation_highTemperature (κ D : ℕ) {d : ℕ} [NeZero d] :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ {β : ℝ}, 0 ≤ β → β ≤ β₀ → ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} {S : Fin N → Finset V} (_ : 1 ≤ N)
      (G : SimpleGraph ((V × Bool) ⊕ Empty))
      (_ : BoundedGeometry G (fun i ↦ (S i).map (systemSite V)) (pair Empty) κ)
      (_ : PolynomialGeometry G (fun i ↦ (S i).map (systemSite V)) κ D)
      (Φ : Interaction (fun _ : V ↦ Fin d) S) (_ : ∀ i, (Φ.term i).IsHermitian)
      (_ : ∀ i, ‖Φ.term i‖ ≤ 1) (_ : ∀ i j, Commute (Φ.term i) (Φ.term j))
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1),
      ∃ φ, systemMarginal φ = density β Φ.hamiltonian ∧
        IsPreparedWithin (bellState V d) φ ε
          (C * N * (1 + Real.log (N / ε)) ^ k) (C * (1 + Real.log (N / ε)) ^ k)
          (C * N * (1 + Real.log (N / ε)) ^ k) := by
  obtain ⟨β₀, hβ₀, hgap⟩ := exists_isGapped κ D (d := d)
  refine ⟨β₀, hβ₀, fun {β} hβ hβ1 ↦ ?_⟩
  obtain ⟨C, k, hC, h⟩ := exists_preparation_depth hβ one_half_pos κ D (d := d)
  refine ⟨C, k, hC, ?_⟩
  intro V _ _ N S hN G hG hG' Φ hΦ hΦ1 hc ε hε hε1
  exact h hN G hG hG' Φ hΦ hΦ1 hc
    (fun s _ ↦ hgap G hG hG' Φ hΦ hΦ1 hc hβ hβ1 (onFilters s)) ε hε hε1

end Gibbs

end TNLean.PEPS
