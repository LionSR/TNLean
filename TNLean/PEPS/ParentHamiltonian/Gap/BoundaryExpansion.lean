/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import QICLean.ManyBody.Dynamics.Interaction
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.ODE.Gronwall
import QICLean.Analysis.Exponential.ExponentialSeries

/-!
# Imaginary-time estimates by growth of the boundary support

Start with a boundary observable supported on a set `D`. Commuting it with
a term which meets `D` increases its support to at most `step D i`. Charge
the term an exponential weight for the number of new sites. If the total
weighted norm is at most `a * D.card + b`, an initial observable on `D`
grows at rate `2 * (a * D.card + b)`. Removing terms which can only occur
after reaching size `L` costs an extra exponential factor in `D.card - L`.

The proof treats an evolution and its difference from a truncation at once.
After a deleted term is used, only the untruncated evolution remains. The
induction is a differential inequality on all admissible supports, with an
error term that tends to zero. There is no finite-range assumption.
-/

@[expose] public section

open NormedSpace ManyBody Finset
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Overlap.Boundary

variable {I ι : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {S : ι → Finset I}

local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- Allowed growth of the support of a boundary observable. Here `μ` is
the decay rate left over after one unit of imaginary time. -/
structure Expansion (Φ : Interaction X S) (s : Finset ι) (a b μ : ℝ) where
  /-- The supports considered in the estimate. -/
  valid : Finset I → Prop
  /-- An upper bound on the support after a commutator. -/
  step : Finset I → ι → Finset I
  /-- Any nontrivial commutator remains in the family. -/
  next : ∀ D, valid D → ∀ i ∈ s, ¬ Disjoint (S i) D →
    valid (step D i) ∧ D ⊆ step D i ∧ S i ⊆ step D i
  /-- Per-site cost plus a uniform cost for the outer boundary. -/
  bound : ∀ D, valid D →
    ∑ i ∈ s with ¬ Disjoint (S i) D,
      ‖Φ.term i‖ * Real.exp ((μ + 2 * a) * (((step D i).card : ℝ) - D.card)) ≤
        a * D.card + b

namespace Expansion

variable {Φ : Interaction X S} {s u : Finset ι} {a b μ : ℝ}
    (p : Expansion Φ s a b μ)

/-- Within the family of supports, all terms removed in the truncation
require a region of size at least `L`. -/
def Beyond (u : Finset ι) (L : ℕ) : Prop :=
  ∀ D, p.valid D → ∀ i ∈ s, S i ⊆ D → i ∉ u → L ≤ D.card

variable (Φ s u) (z : ℂ)

private noncomputable def flow (A : Op) (t : ℝ) : Op :=
  let H := z • ∑ i ∈ s, Φ.term i
  exp (t • H) * A * exp (-(t • H))

private noncomputable def bracket (i : ι) (A : Op) : Op :=
  (z • Φ.term i) * A - A * (z • Φ.term i)

open Classical in
/-- The flag `c` records whether the truncated evolution still contributes. -/
private noncomputable def difference (c : Prop) (A : Op) (t : ℝ) : Op :=
  flow Φ s z A t - if c then flow Φ u z A t else 0

private lemma flow_deriv (A : Op) (t : ℝ) :
    HasDerivAt (flow Φ s z A) (∑ i ∈ s, flow Φ s z (bracket Φ z i A) t) t := by
  let H := z • ∑ i ∈ s, Φ.term i
  let : NormedAlgebra ℚ Op := .restrictScalars ℚ ℝ Op
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) H t).mul_const A
  have h' := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-H) t
  simp only [smul_neg] at h'
  refine (h.mul h').congr_deriv ?_
  have hb : ∑ i ∈ s, bracket Φ z i A = H * A - A * H := by
    simp only [bracket, H, Finset.smul_sum, sum_sub_distrib, sum_mul, mul_sum]
  change _ = ∑ i ∈ s, exp (t • H) * bracket Φ z i A * exp (-(t • H))
  rw [← sum_mul, ← mul_sum, hb]
  noncomm_ring

variable {Φ s u z}

private lemma difference_deriv (hu : u ⊆ s) (c : Prop) {D : Finset I} {A : Op}
    (hA : A ∈ supportedOperators X D) (t : ℝ) :
    HasDerivAt (difference Φ s u z c A)
      (∑ i ∈ s with ¬ Disjoint (S i) D,
        difference Φ s u z (c ∧ i ∈ u) (bracket Φ z i A) t) t := by
  classical
  rw [sum_filter_of_ne (f := fun i ↦
    difference Φ s u z (c ∧ i ∈ u) (bracket Φ z i A) t) ?_]
  · unfold difference
    by_cases hc : c
    · simp only [ite_eq_left hc, and_iff_right hc, sum_sub_distrib, ← sum_filter,
        filter_mem_eq_inter, inter_eq_right.mpr hu]
      exact (flow_deriv Φ s z A t).sub (flow_deriv Φ u z A t)
    · simpa [hc] using flow_deriv Φ s z A t
  · intro i _ hn hi
    have hc := (isLocalNet_supportedOperators X).commute_of_disjoint hi (Φ.mem i) hA
    have he : bracket Φ z i A = 0 := by
      rw [bracket, smul_mul_assoc, mul_smul_comm, hc.eq, sub_self]
    exact hn (by simp [he, difference, flow])

private lemma bracket_supported {A : Op} {D F : Finset I} {i : ι}
    (hA : A ∈ supportedOperators X D) (hd : D ⊆ F) (hi : S i ⊆ F) :
    bracket Φ z i A ∈ supportedOperators X F := by
  have ha := supportedOperators_mono hd hA
  have hb := (supportedOperators X F).smul_mem (supportedOperators_mono hi (Φ.mem i)) z
  exact (supportedOperators X F).sub_mem ((supportedOperators X F).mul_mem hb ha)
    ((supportedOperators X F).mul_mem ha hb)

private lemma bracket_norm (hz : ‖z‖ ≤ 1) (i : ι) (A : Op) :
    ‖bracket Φ z i A‖ ≤ 2 * ‖Φ.term i‖ * ‖A‖ := by
  have h : ‖z • Φ.term i‖ ≤ ‖Φ.term i‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hz
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  rw [two_mul, add_mul, mul_comm ‖A‖]
  gcongr

private noncomputable def weight (a b μ : ℝ) (L : ℕ) (D : Finset I) (t : ℝ) : ℝ :=
  Real.exp (μ * ((D.card : ℝ) - L) + 2 * t * (a * D.card + b))

private noncomputable def error (J : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  2 * (1 / 2) ^ k * Real.exp (4 * t * J)

omit [Fintype I] [DecidableEq I] in
private lemma weight_pos {L : ℕ} {D : Finset I} {t : ℝ} :
    0 < weight a b μ L D t := Real.exp_pos _

private lemma error_pos {J t : ℝ} {k : ℕ} : 0 < error J k t := by
  unfold error
  positivity

omit [Fintype I] [DecidableEq I] in
private lemma weight_step {D F : Finset I} (hDF : D ⊆ F) (ha : 0 ≤ a)
    {t : ℝ} (ht : t ≤ 1) (L : ℕ) :
    weight a b μ L F t ≤
      Real.exp ((μ + 2 * a) * ((F.card : ℝ) - D.card)) * weight a b μ L D t := by
  have h : (D.card : ℝ) ≤ F.card := by exact_mod_cast card_le_card hDF
  rw [weight, weight, ← Real.exp_add, Real.exp_le_exp]
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) ha) (sub_nonneg.mpr h)]

omit [Fintype I] [DecidableEq I] in
private lemma majorant_deriv (a b μ J : ℝ) (L : ℕ) (D : Finset I) (k : ℕ)
    (t C : ℝ) :
    HasDerivAt (fun x ↦ (weight a b μ L D x + error J (k + 1) x) * C)
      ((2 * (a * D.card + b) * weight a b μ L D t + 2 * J * error J k t) * C) t := by
  have hd := hasDerivAt_id' t
  have h₁ := (((hd.const_mul 2).mul_const (a * D.card + b)).const_add
    (μ * ((D.card : ℝ) - L))).exp
  have h₂ := ((hd.const_mul 4).mul_const J).exp.const_mul (2 * (1 / 2) ^ (k + 1))
  refine ((h₁.add h₂).mul_const C).congr_deriv ?_
  unfold weight error
  ring

private lemma norm_flow_le [Nonempty (Config X)] (hz : ‖z‖ ≤ 1)
    (hu : u ⊆ s) (A : Op) {t : ℝ} (ht : 0 ≤ t) :
    ‖flow Φ u z A t‖ ≤ Real.exp (4 * t * (∑ i ∈ s, ‖Φ.term i‖)) * ‖A‖ := by
  let H := z • ∑ i ∈ u, Φ.term i
  let J := ∑ i ∈ s, ‖Φ.term i‖
  have hH : ‖H‖ ≤ J := by
    unfold H
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans ((norm_sum_le _ _).trans
      (sum_le_sum_of_subset_of_nonneg hu fun _ _ _ ↦ norm_nonneg _))
  have hJ : 0 ≤ J := (norm_nonneg _).trans hH
  have he : ‖t • H‖ ≤ 2 * t * J := by
    rw [norm_smul, Real.norm_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left hH ht).trans (by nlinarith)
  have h₁ := (norm_exp_le_real_exp_norm (t • H)).trans (Real.exp_le_exp.mpr he)
  have h₂ := (norm_exp_le_real_exp_norm (-(t • H))).trans
    (Real.exp_le_exp.mpr (show ‖-(t • H)‖ ≤ 2 * t * J by rwa [norm_neg]))
  change ‖exp (t • H) * A * exp (-(t • H))‖ ≤ _
  calc
    _ ≤ Real.exp (2 * t * J) * ‖A‖ * Real.exp (2 * t * J) := by
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ h₂ (norm_nonneg _) (by positivity))
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    _ = _ := by
      rw [mul_right_comm, ← Real.exp_add]
      change Real.exp _ * ‖A‖ = Real.exp (4 * t * J) * ‖A‖
      ring_nf

private lemma norm_difference_le [Nonempty (Config X)] (hz : ‖z‖ ≤ 1)
    (hu : u ⊆ s) (c : Prop) (A : Op) {t : ℝ} (ht : 0 ≤ t) :
    ‖difference Φ s u z c A t‖ ≤ error (∑ i ∈ s, ‖Φ.term i‖) 0 t * ‖A‖ := by
  classical
  unfold difference error
  refine (norm_sub_le _ _).trans ((add_le_add (norm_flow_le hz (Subset.refl s) A ht)
    (show ‖if c then flow Φ u z A t else 0‖ ≤
      Real.exp (4 * t * ∑ i ∈ s, ‖Φ.term i‖) * ‖A‖ from ?_)).trans (by ring_nf; exact le_rfl))
  split
  · exact norm_flow_le hz hu A ht
  · rw [norm_zero]
    positivity

/-- A simultaneous estimate on every allowed starting support, including
the untruncated evolution once the cost of an omitted term has been paid. -/
private def Estimate (z : ℂ) (u : Finset ι) (L k : ℕ) : Prop :=
  ∀ c : Prop, ∀ D, p.valid D → (¬c → L ≤ D.card) → ∀ A ∈ supportedOperators X D,
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖difference Φ s u z c A t‖ ≤
      (weight a b μ L D t + error (∑ i ∈ s, ‖Φ.term i‖) k t) * ‖A‖

variable {p} {L k : ℕ} {D : Finset I} {c : Prop}

private lemma deriv_bound {A : Op} (hk : p.Estimate z u L k) (hd : p.Beyond u L)
    (ha : 0 ≤ a) (hz : ‖z‖ ≤ 1) (hD : p.valid D) (hc : ¬c → L ≤ D.card)
    (hA : A ∈ supportedOperators X D) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖∑ i ∈ s with ¬ Disjoint (S i) D,
      difference Φ s u z (c ∧ i ∈ u) (bracket Φ z i A) t‖ ≤
    (2 * (a * D.card + b) * weight a b μ L D t +
      2 * (∑ i ∈ s, ‖Φ.term i‖) * error (∑ i ∈ s, ‖Φ.term i‖) k t) * ‖A‖ := by
  let W := weight a b μ L D t
  let E := error (∑ i ∈ s, ‖Φ.term i‖) k t
  let F := fun i ↦ Real.exp ((μ + 2 * a) * (((p.step D i).card : ℝ) - D.card))
  let T := s.filter fun i ↦ ¬ Disjoint (S i) D
  have hw : 0 < W := weight_pos
  have he : 0 < E := error_pos
  have hsum : ∑ i ∈ T, ‖Φ.term i‖ ≤ ∑ i ∈ s, ‖Φ.term i‖ :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ norm_nonneg _
  calc
    _ ≤ ∑ i ∈ T, (2 * (‖Φ.term i‖ * F i) * W + 2 * ‖Φ.term i‖ * E) * ‖A‖ := by
      refine norm_sum_le_of_le _ fun i hi ↦ ?_
      obtain ⟨hi, hn⟩ := mem_filter.mp hi
      obtain ⟨hv, hdf, hif⟩ := p.next D hD i hi hn
      have hl : ¬ (c ∧ i ∈ u) → L ≤ (p.step D i).card := by
        intro ht'
        by_cases h : i ∈ u
        · exact (hc (fun hc' ↦ ht' ⟨hc', h⟩)).trans (card_le_card hdf)
        · exact hd _ hv i hi hif h
      refine (hk _ _ hv hl _ (bracket_supported hA hdf hif) t ht).trans ?_
      have hs : weight a b μ L (p.step D i) t ≤ F i * W := weight_step hdf ha ht.2 L
      have hf : 0 < F i := Real.exp_pos _
      exact (mul_le_mul (add_le_add hs (le_refl E)) (bracket_norm hz i A)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    _ = (2 * (∑ i ∈ T, ‖Φ.term i‖ * F i) * W +
        2 * (∑ i ∈ T, ‖Φ.term i‖) * E) * ‖A‖ := by
      rw [← sum_mul, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (p.bound _ hD) zero_le_two) hw.le)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum zero_le_two) he.le))
      (norm_nonneg _)

private lemma estimate [Nonempty (Config X)] (hd : p.Beyond u L)
    (ha : 0 ≤ a) (hμ : 0 ≤ μ) (hz : ‖z‖ ≤ 1) (hu : u ⊆ s) (k : ℕ) :
    p.Estimate z u L k := by
  induction k with
  | zero =>
    intro c D hD hc A hA t ht
    exact (norm_difference_le hz hu c A ht.1).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left weight_pos.le) (norm_nonneg _))
  | succ k ih =>
    intro c D hD hc A hA t ht
    let J := ∑ i ∈ s, ‖Φ.term i‖
    have h₀ : ‖difference Φ s u z c A 0‖ ≤
        (weight a b μ L D 0 + error J (k + 1) 0) * ‖A‖ := by
      have hw : 0 < weight a b μ L D 0 := weight_pos
      have he : 0 < error J (k + 1) 0 := error_pos
      by_cases h : c
      · simpa [difference, h, flow] using
          (mul_nonneg (add_nonneg hw.le he.le) (norm_nonneg A))
      · have hL : (L : ℝ) ≤ D.card := by exact_mod_cast hc h
        have hW : 1 ≤ weight a b μ L D 0 := by
          simp only [weight, mul_zero, zero_mul, add_zero]
          exact Real.one_le_exp (mul_nonneg hμ (sub_nonneg.mpr hL))
        simpa [difference, h, flow] using
          (le_mul_of_one_le_left (norm_nonneg A) (hW.trans (le_add_of_nonneg_right he.le)))
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun x _ ↦ (difference_deriv (z := z) hu c hA x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (difference_deriv (z := z) hu c hA x).hasDerivWithinAt) h₀
      (fun x ↦ majorant_deriv a b μ J L D k x ‖A‖)
      (fun _ h ↦ deriv_bound ih hd ha hz hD hc hA ⟨h.1, h.2.le⟩) ht

variable [Nonempty (Config X)]

private lemma localized {A : Op} (hd : p.Beyond u L)
    (ha : 0 ≤ a) (hμ : 0 ≤ μ) (hz : ‖z‖ ≤ 1) (hu : u ⊆ s)
    (hD : p.valid D) (hc : ¬c → L ≤ D.card) (hA : A ∈ supportedOperators X D)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖difference Φ s u z c A t‖ ≤
      Real.exp ((μ + 2 * a) * D.card + 2 * b - μ * L) * ‖A‖ := by
  let J := ∑ i ∈ s, ‖Φ.term i‖
  have he : Filter.Tendsto (fun k ↦ error J k t) Filter.atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simpa [error] using (h.const_mul 2).mul_const (Real.exp (4 * t * J))
  have hn := ge_of_tendsto ((he.const_add (weight a b μ L D t)).mul_const ‖A‖)
    (Filter.Eventually.of_forall fun k ↦ estimate hd ha hμ hz hu k c _ hD hc A hA t ht)
  rw [add_zero] at hn
  refine hn.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  have hcost : 0 ≤ a * D.card + b :=
    (sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (p.bound D hD)
  linarith [mul_nonneg (sub_nonneg.mpr ht.2) hcost]

/-- Uniform norm bound for a local observable under imaginary time evolution
when the expansion is controlled by the weighted boundary strength. -/
theorem norm_conjugation_le {A : Op} (ha : 0 ≤ a) (hμ : 0 ≤ μ)
    (hz : ‖z‖ ≤ 1) (hD : p.valid D) (hA : A ∈ supportedOperators X D)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let H := z • ∑ i ∈ s, Φ.term i
    ‖exp (t • H) * A * exp (-(t • H))‖ ≤
      Real.exp ((μ + 2 * a) * D.card + 2 * b) * ‖A‖ := by
  have hd : p.Beyond s 0 := fun _ _ _ _ _ _ ↦ Nat.zero_le _
  simpa [difference, flow] using localized (c := False) hd ha hμ hz (Subset.refl s)
    hD (fun _ ↦ Nat.zero_le _) hA ht

/-- **Locality by support growth.** If the omitted terms require a support of
size at least `L`, truncation saves the factor `exp (-μ L)`. The prefactor
depends only on the initial support size and the growth bounds. -/
theorem norm_conjugation_sub_le {A : Op} (hd : p.Beyond u L)
    (ha : 0 ≤ a) (hμ : 0 ≤ μ) (hz : ‖z‖ ≤ 1) (hu : u ⊆ s)
    (hD : p.valid D) (hA : A ∈ supportedOperators X D)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let H := z • ∑ i ∈ s, Φ.term i
    let K := z • ∑ i ∈ u, Φ.term i
    ‖exp (t • H) * A * exp (-(t • H)) - exp (t • K) * A * exp (-(t • K))‖ ≤
      Real.exp ((μ + 2 * a) * D.card + 2 * b - μ * L) * ‖A‖ := by
  simpa [difference, flow] using localized (c := True) hd ha hμ hz hu hD
    (fun h ↦ (h trivial).elim) hA ht

end Expansion

end TNLean.PEPS.Overlap.Boundary
