/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryGram
public import QICLean.ManyBody.Dynamics.Interaction
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.ODE.Gronwall
import QICLean.Analysis.Exponential.ExponentialSeries
import QICLean.Analysis.Exponential.RelativeExponential

/-!
# Imaginary-time estimates by growth of the boundary support

Start with a boundary observable supported on a set `D`. Commuting it with
a term which meets `D` enlarges its support to at most `D ∪ S i`. Charge
the term an exponential weight for the increase of a monotone size function,
for example the length of the shortest interval containing the support.
If the total weighted norm is at most `a * size D + b`, the differential
inequality gives rate `2 * (a * size D + b)`. Removing terms which can only
occur after reaching size `L` gains a factor exponential in `size D - L`.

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
  /-- Size may measure an enclosing interval, including unoccupied slots. -/
  size : Finset I → ℕ
  /-- Enlarging the support cannot decrease its size. -/
  mono : Monotone size
  /-- The supports considered in the estimate. -/
  valid : Finset I → Prop
  /-- Enlargements of admissible supports remain admissible. -/
  closed : ∀ D, valid D → ∀ F, D ⊆ F → valid F
  /-- Per-site cost plus a uniform cost for the outer boundary. -/
  bound : ∀ D, valid D →
    ∑ i ∈ s with ¬ Disjoint (S i) D,
      ‖Φ.term i‖ * Real.exp ((μ + 2 * a) * ((size (D ∪ S i) : ℝ) - size D)) ≤
        a * size D + b

namespace Expansion

variable {Φ : Interaction X S} {s u : Finset ι} {a b μ : ℝ}
    (p : Expansion Φ s a b μ)

/-- Within the family of supports, all terms removed in the truncation
require a region of size at least `L`. -/
def Beyond (u : Finset ι) (L : ℕ) : Prop :=
  ∀ D, p.valid D → ∀ i ∈ s, S i ⊆ D → i ∉ u → L ≤ p.size D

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

private noncomputable def weight (a b μ : ℝ) (L : ℕ) (D : ℕ) (t : ℝ) : ℝ :=
  Real.exp (μ * ((D : ℝ) - L) + 2 * t * (a * D + b))

private noncomputable def error (J : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  2 * (1 / 2) ^ k * Real.exp (4 * t * J)

private lemma weight_pos {L : ℕ} {D : ℕ} {t : ℝ} :
    0 < weight a b μ L D t := Real.exp_pos _

private lemma error_pos {J t : ℝ} {k : ℕ} : 0 < error J k t := by
  unfold error
  positivity

private lemma weight_step {D F : ℕ} (hDF : D ≤ F) (ha : 0 ≤ a)
    {t : ℝ} (ht : t ≤ 1) (L : ℕ) :
    weight a b μ L F t ≤
      Real.exp ((μ + 2 * a) * ((F : ℝ) - D)) * weight a b μ L D t := by
  have h : (D : ℝ) ≤ F := by exact_mod_cast hDF
  rw [weight, weight, ← Real.exp_add, Real.exp_le_exp]
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) ha) (sub_nonneg.mpr h)]

private lemma majorant_deriv (a b μ J : ℝ) (L : ℕ) (D : ℕ) (k : ℕ)
    (t C : ℝ) :
    HasDerivAt (fun x ↦ (weight a b μ L D x + error J (k + 1) x) * C)
      ((2 * (a * D + b) * weight a b μ L D t + 2 * J * error J k t) * C) t := by
  have hd := hasDerivAt_id' t
  have h₁ := (((hd.const_mul 2).mul_const (a * D + b)).const_add
    (μ * ((D : ℝ) - L))).exp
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
  ∀ c : Prop, ∀ D, p.valid D → (¬c → L ≤ p.size D) → ∀ A ∈ supportedOperators X D,
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖difference Φ s u z c A t‖ ≤
      (weight a b μ L (p.size D) t + error (∑ i ∈ s, ‖Φ.term i‖) k t) * ‖A‖

variable {p} {L k : ℕ} {D : Finset I} {c : Prop}

private lemma deriv_bound {A : Op} (hk : p.Estimate z u L k) (hd : p.Beyond u L)
    (ha : 0 ≤ a) (hz : ‖z‖ ≤ 1) (hD : p.valid D) (hc : ¬c → L ≤ p.size D)
    (hA : A ∈ supportedOperators X D) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖∑ i ∈ s with ¬ Disjoint (S i) D,
      difference Φ s u z (c ∧ i ∈ u) (bracket Φ z i A) t‖ ≤
    (2 * (a * p.size D + b) * weight a b μ L (p.size D) t +
      2 * (∑ i ∈ s, ‖Φ.term i‖) * error (∑ i ∈ s, ‖Φ.term i‖) k t) * ‖A‖ := by
  let W := weight a b μ L (p.size D) t
  let E := error (∑ i ∈ s, ‖Φ.term i‖) k t
  let F := fun i ↦ Real.exp ((μ + 2 * a) * ((p.size (D ∪ S i) : ℝ) - p.size D))
  let T := s.filter fun i ↦ ¬ Disjoint (S i) D
  have hw : 0 < W := weight_pos
  have he : 0 < E := error_pos
  have hsum : ∑ i ∈ T, ‖Φ.term i‖ ≤ ∑ i ∈ s, ‖Φ.term i‖ :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ norm_nonneg _
  calc
    _ ≤ ∑ i ∈ T, (2 * (‖Φ.term i‖ * F i) * W + 2 * ‖Φ.term i‖ * E) * ‖A‖ := by
      refine norm_sum_le_of_le _ fun i hi ↦ ?_
      have hi := (mem_filter.mp hi).1
      have hdf : D ⊆ D ∪ S i := subset_union_left
      have hif : S i ⊆ D ∪ S i := subset_union_right
      have hv := p.closed D hD _ hdf
      have hl : ¬ (c ∧ i ∈ u) → L ≤ p.size (D ∪ S i) := by
        intro ht'
        by_cases h : i ∈ u
        · exact (hc (fun hc' ↦ ht' ⟨hc', h⟩)).trans (p.mono hdf)
        · exact hd _ hv i hi hif h
      refine (hk _ _ hv hl _ (bracket_supported hA hdf hif) t ht).trans ?_
      have hs : weight a b μ L (p.size (D ∪ S i)) t ≤ F i * W :=
        weight_step (p.mono hdf) ha ht.2 L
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
        (weight a b μ L (p.size D) 0 + error J (k + 1) 0) * ‖A‖ := by
      have hw : 0 < weight a b μ L (p.size D) 0 := weight_pos
      have he : 0 < error J (k + 1) 0 := error_pos
      by_cases h : c
      · simpa [difference, h, flow] using
          (mul_nonneg (add_nonneg hw.le he.le) (norm_nonneg A))
      · have hL : (L : ℝ) ≤ p.size D := by exact_mod_cast hc h
        have hW : 1 ≤ weight a b μ L (p.size D) 0 := by
          simp only [weight, mul_zero, zero_mul, add_zero]
          exact Real.one_le_exp (mul_nonneg hμ (sub_nonneg.mpr hL))
        simpa [difference, h, flow] using
          (le_mul_of_one_le_left (norm_nonneg A) (hW.trans (le_add_of_nonneg_right he.le)))
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun x _ ↦ (difference_deriv (z := z) hu c hA x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (difference_deriv (z := z) hu c hA x).hasDerivWithinAt) h₀
      (fun x ↦ majorant_deriv a b μ J L (p.size D) k x ‖A‖)
      (fun _ h ↦ deriv_bound ih hd ha hz hD hc hA ⟨h.1, h.2.le⟩) ht

variable [Nonempty (Config X)]

private lemma localized {A : Op} (hd : p.Beyond u L)
    (ha : 0 ≤ a) (hμ : 0 ≤ μ) (hz : ‖z‖ ≤ 1) (hu : u ⊆ s)
    (hD : p.valid D) (hc : ¬c → L ≤ p.size D) (hA : A ∈ supportedOperators X D)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖difference Φ s u z c A t‖ ≤
      Real.exp ((μ + 2 * a) * p.size D + 2 * b - μ * L) * ‖A‖ := by
  let J := ∑ i ∈ s, ‖Φ.term i‖
  have he : Filter.Tendsto (fun k ↦ error J k t) Filter.atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simpa [error] using (h.const_mul 2).mul_const (Real.exp (4 * t * J))
  have hn := ge_of_tendsto ((he.const_add (weight a b μ L (p.size D) t)).mul_const ‖A‖)
    (Filter.Eventually.of_forall fun k ↦ estimate hd ha hμ hz hu k c _ hD hc A hA t ht)
  rw [add_zero] at hn
  refine hn.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  have hcost : 0 ≤ a * p.size D + b :=
    (sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (p.bound D hD)
  linarith [mul_nonneg (sub_nonneg.mpr ht.2) hcost]

/-- Uniform norm bound for a local observable under imaginary time evolution
when the expansion is controlled by the weighted boundary strength. -/
theorem norm_conjugation_le {A : Op} (ha : 0 ≤ a) (hμ : 0 ≤ μ)
    (hz : ‖z‖ ≤ 1) (hD : p.valid D) (hA : A ∈ supportedOperators X D)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let H := z • ∑ i ∈ s, Φ.term i
    ‖exp (t • H) * A * exp (-(t • H))‖ ≤
      Real.exp ((μ + 2 * a) * p.size D + 2 * b) * ‖A‖ := by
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
      Real.exp ((μ + 2 * a) * p.size D + 2 * b - μ * L) * ‖A‖ := by
  simpa [difference, flow] using localized (c := True) hd ha hμ hz hu hD
    (fun h ↦ (h trivial).elim) hA ht

section Relative

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

private noncomputable def adjointAt (x p : R) (t : ℝ) : R :=
  exp (t • x) * p * exp (-(t • x))

private noncomputable def relative (x p : R) (t : ℝ) : R :=
  exp (t • x) * exp (-(t • (x + p)))

private lemma relative_deriv (x p : R) (t : ℝ) :
    HasDerivAt (relative x p) (-(adjointAt x p t * relative x p t)) t := by
  let : NormedAlgebra ℚ R := .restrictScalars ℚ ℝ R
  have h₁ := hasDerivAt_exp_smul_const (𝕂 := ℝ) x t
  have h₂ := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-(x + p)) t
  simp only [smul_neg] at h₂
  refine (h₁.mul h₂).congr_deriv ?_
  have h : exp (-(t • x)) * exp (t • x) = 1 := by
    rw [← exp_add_of_commute (Commute.refl (t • x)).neg_left, neg_add_cancel, exp_zero]
  rw [adjointAt, relative, mul_assoc (_ * p), ← mul_assoc (exp (-(t • x))), h, one_mul]
  noncomm_ring

variable [NormOneClass R]

private lemma relative_le {x p : R} {K : ℝ}
    (hx : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖adjointAt x p t‖ ≤ K)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖relative x p t‖ ≤ Real.exp (t * K) := by
  have h := norm_exp_mul_exp_neg_add_le (x := t • x) (p := t • p) (K := t * K)
    fun s hs ↦ by
      rw [smul_smul, mul_smul_comm, smul_mul_assoc, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left
        (hx _ ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩) ht.1
  simpa only [relative, smul_add, norm_one, one_mul] using h

/-- Vary both the generator and the cut perturbation. Comparing the
derivative at a hypothetical first crossing saves one factor of `exp K`. -/
private lemma relative_sub_le {x y p q : R} {K δ : ℝ}
    (hx : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖adjointAt x p t‖ ≤ K)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖adjointAt y q t‖ ≤ K)
    (hxy : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖adjointAt x p t - adjointAt y q t‖ ≤ δ) :
    ‖exp x * exp (-(x + p)) - exp y * exp (-(y + q))‖ ≤ δ * Real.exp K := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hxy 0 ⟨le_rfl, zero_le_one⟩)
  let f := fun t ↦ relative x p t - relative y q t
  let f' := fun t ↦ -(adjointAt x p t * relative x p t) -
    -(adjointAt y q t * relative y q t)
  have hd (t) : HasDerivAt f (f' t) t := (relative_deriv x p t).sub (relative_deriv y q t)
  have hb (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖f' t‖ ≤ K * ‖f t‖ + δ * Real.exp (t * K) := by
    have he : f' t = -(adjointAt x p t * f t +
        (adjointAt x p t - adjointAt y q t) * relative y q t) := by
      unfold f' f
      noncomm_ring
    rw [he, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hx t ht) (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul (hxy t ht) (relative_le hy ht) (norm_nonneg _) hδ)))
  apply le_of_forall_pos_le_add
  intro ε hε
  let c := δ + ε / Real.exp K
  let B := fun t ↦ c * t * Real.exp (t * K)
  have hdB (t) : HasDerivAt B (K * B t + c * Real.exp (t * K)) t := by
    have h := hasDerivAt_id' t
    refine ((h.const_mul c).mul (h.mul_const K).exp).congr_deriv ?_
    unfold B
    ring
  have hg := image_norm_le_of_norm_deriv_right_lt_deriv_boundary (a := 0) (b := 1)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).hasDerivWithinAt) (by simp [B, f, relative]) hdB
    (fun t ht he ↦ (hb t ⟨ht.1, ht.2.le⟩).trans_lt (by
      rw [he]
      exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right
        (lt_add_of_pos_right δ (div_pos hε (Real.exp_pos _))) (Real.exp_pos _))))
    (x := 1) ⟨zero_le_one, le_rfl⟩
  simpa [f, B, relative, c, add_mul, Real.exp_ne_zero] using hg

end Relative

section Cut

/-- Removing interaction terms preserves every growth bound. -/
def restrict (p : Expansion Φ s a b μ) {v : Finset ι} (hv : v ⊆ s) :
    Expansion Φ v a b μ where
  size := p.size
  mono := p.mono
  valid := p.valid
  closed := p.closed
  bound D hD := (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hv)
    fun _ _ _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (p.bound D hD)

/-- A perturbation consisting of terms, each with an admissible
initial support. The supports need not be contained in a common small set. -/
structure Perturbation (p : Expansion Φ s a b μ) (r : Finset ι) (K : ℝ) where
  /-- The crossing terms have admissible supports. -/
  valid : ∀ i ∈ r, p.valid (S i)
  /-- A weighted norm bound on the perturbation. -/
  bound : ∑ i ∈ r, Real.exp ((μ + 2 * a) * p.size (S i) + 2 * b) * ‖Φ.term i‖ ≤ K

namespace Perturbation

variable {r v : Finset ι} {K : ℝ} (q : p.Perturbation r K)

include q in
private lemma norm_le {u : Finset ι} (ha : 0 ≤ a) (hμ : 0 ≤ μ) (hz : ‖z‖ ≤ 1)
    (hu : u ⊆ s) (hv : v ⊆ r) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖adjointAt (z • ∑ i ∈ u, Φ.term i) (z • ∑ i ∈ v, Φ.term i) t‖ ≤ K := by
  unfold adjointAt
  rw [show (z • ∑ i ∈ v, Φ.term i) = ∑ i ∈ v, z • Φ.term i by rw [Finset.smul_sum],
    mul_sum, sum_mul]
  refine (norm_sum_le_of_le _ ?_).trans
    ((sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ ↦
      mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).trans q.bound)
  intro i hi
  have hA := (supportedOperators X (S i)).smul_mem
    (Φ.mem i) z
  have hD : (p.restrict hu).valid (S i) := q.valid i (hv hi)
  refine (norm_conjugation_le ha hμ hz hD hA ht).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hz

include q in
private lemma sub_le (ha : 0 ≤ a) (hμ : 0 ≤ μ) (hz : ‖z‖ ≤ 1)
    (hu : u ⊆ s) (hd : p.Beyond u L) (hv : v ⊆ r)
    (hl : ∀ i ∈ r, i ∉ v → L ≤ p.size (S i))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖adjointAt (z • ∑ i ∈ s, Φ.term i) (z • ∑ i ∈ r, Φ.term i) t -
      adjointAt (z • ∑ i ∈ u, Φ.term i) (z • ∑ i ∈ v, Φ.term i) t‖ ≤
      K * Real.exp (-μ * L) := by
  classical
  have he : adjointAt (z • ∑ i ∈ s, Φ.term i) (z • ∑ i ∈ r, Φ.term i) t -
      adjointAt (z • ∑ i ∈ u, Φ.term i) (z • ∑ i ∈ v, Φ.term i) t =
      ∑ i ∈ r, difference Φ s u z (i ∈ v) (z • Φ.term i) t := by
    simp only [difference, sum_sub_distrib, flow, adjointAt, Finset.smul_sum, mul_sum, sum_mul]
    congr 1
    symm
    refine (sum_subset hv ?_).symm.trans (sum_congr rfl fun i hi ↦ ?_)
    · exact fun i _ hi ↦ ite_eq_right hi
    · exact ite_eq_left hi
  rw [he]
  refine (norm_sum_le _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right q.bound (Real.exp_pos _).le))
  rw [sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  have hA := (supportedOperators X (S i)).smul_mem
    (Φ.mem i) z
  have he' := localized hd ha hμ hz hu (q.valid i hi) (hl i hi) hA ht
  rw [sub_eq_add_neg, ← neg_mul, Real.exp_add, mul_right_comm, norm_smul] at he'
  exact he'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hz)
      (Real.exp_pos _).le) (Real.exp_pos _).le)

include q in
/-- **Locality of a relative exponential.** Truncate the generator and the
perturbation at the same time. The error is at most `K exp(K - μ L)`. -/
theorem cut (ha : 0 ≤ a) (hμ : 0 ≤ μ) (hz : ‖z‖ ≤ 1)
    (hu : u ⊆ s) (hd : p.Beyond u L) (hv : v ⊆ r)
    (hl : ∀ i ∈ r, i ∉ v → L ≤ p.size (S i)) :
    let H := z • ∑ i ∈ s, Φ.term i
    let P := z • ∑ i ∈ r, Φ.term i
    let H' := z • ∑ i ∈ u, Φ.term i
    let P' := z • ∑ i ∈ v, Φ.term i
    CutEstimate (H + P) H (exp H' * exp (-(H' + P')))
      (Real.exp K) (K * Real.exp (-μ * L) * Real.exp K) := by
  have h₁ := q.norm_le ha hμ hz (Subset.refl s) (Subset.refl r)
  have h₂ := q.norm_le ha hμ hz hu hv
  exact ⟨by simpa using norm_exp_mul_exp_neg_add_le h₁,
    by simpa using norm_exp_add_mul_exp_neg_le h₁,
    by simpa using norm_exp_mul_exp_neg_add_le h₂,
    relative_sub_le h₁ h₂ (q.sub_le ha hμ hz hu hd hv hl)⟩

end Perturbation

end Cut

end Expansion

end TNLean.PEPS.Overlap.Boundary
