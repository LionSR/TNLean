/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoxTorus
public import TNLean.PEPS.ParentHamiltonian.Gap.BoxSpectrum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Endpoint weights attaining the sharp box constant

Split an edge into its two endpoints. Place half the sum of their torsion
values in a common component, half their difference in the component
indexed by its direction. Summing the squares averages parallel edges
with the same endpoint choice and perpendicular edges independently.

For fixed dimension this realizes the inverse torsion coefficient of
`BoxWeights.eventually_lt_scaled` with only `d+1` squares per translate.
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Topology ComplexOrder

namespace TNLean.PEPS.BoxWeights.Endpoint

open TNLean.PEPS.BoxWeights.Lattice Torus

variable {d m L : ℕ} [NeZero d] [NeZero m]

/-- Translate the zero extension to the interior of the larger box. -/
def interior (m : ℕ) [NeZero m] (x : Vec d) : ℝ := field d m (x - 1)

/-- The main profile is common to all directions. Each correction has
support only on edges of a single direction. -/
def weight (m : ℕ) [NeZero m] (i : Fin d) (x : Vec d) : Option (Fin d) → ℝ
  | none => (interior m x + interior m (x - axis i)) / 2
  | some j => if i = j then (interior m x - interior m (x - axis i)) / 2 else 0

private lemma interior_mem {x : Vec d} (h : interior m x ≠ 0) (i : Fin d) :
    1 ≤ x i ∧ x i ≤ m := by
  by_contra hn
  exact h (extend_zero_of_outside (torsion d m) (z := x - 1) i
    (by simp only [Pi.sub_apply, Pi.one_apply]; omega))

private lemma support (i : Fin d) (x : Vec d) (h : x ∉ cells (m + 1) i)
    (a : Option (Fin d)) : weight m i x a = 0 := by
  have hx : interior m x = 0 := by
    by_contra hx
    refine h (mem_cells.mpr fun j ↦ ?_)
    have := interior_mem hx j
    split <;> omega
  have hy : interior m (x - axis i) = 0 := by
    by_contra hy
    refine h (mem_cells.mpr fun j ↦ ?_)
    have := interior_mem hy j
    by_cases hj : j = i <;> simp [hj] at * <;> omega
  cases a <;> simp [weight, hx, hy]

private lemma mass (v : Vec d) :
    HasSum (fun x ↦ interior m (x + v)) (rigidity d m) := by
  have h : HasSum (field d m) (rigidity d m) := by
    have hs := (summable_extend_mul (torsion d m) (fun _ ↦ 1)).hasSum
    rw [extend_sum] at hs
    simpa only [mul_one, field, rigidity] using hs
  refine ((Equiv.addRight (v - 1)).hasSum_iff.mpr h).congr_fun fun x ↦ ?_
  simp [interior, add_sub_assoc]

theorem sum_weight (i : Fin d) :
    ∑' x, weight m i x none = rigidity d m := by
  have h := ((mass (m := m) (0 : Vec d)).add (mass (m := m) (-axis i))).div_const 2
  rw [add_self_div_two] at h
  exact (h.congr_fun fun x ↦ by simp [weight, sub_eq_add_neg]).tsum_eq

private lemma moment (s t : Vec d) :
    HasSum (fun x ↦ interior m (x + s) * interior m (x + t)) (corr m (t - s)) := by
  have h : HasSum (fun x ↦ field d m x * field d m (x + (t - s))) (corr m (t - s)) := by
    rw [corr_eq_tsum]
    exact (summable_extend_mul (torsion d m) _).hasSum
  refine ((Equiv.addRight (s - 1)).hasSum_iff.mpr h).congr_fun fun x ↦ ?_
  simp only [Function.comp_apply, Equiv.coe_addRight, interior]
  congr 2 <;> abel

theorem parallel (i : Fin d) (z : Vec d) : score (weight m) i i z = corr m z := by
  have h := ((moment (m := m) 0 z).add (moment (m := m) (-axis i) (z - axis i))).div_const 2
  rw [sub_zero, sub_neg_eq_add, sub_add_cancel, add_self_div_two] at h
  unfold score
  refine (h.congr_fun fun x ↦ ?_).tsum_eq
  rw [Fintype.sum_option]
  simp [weight, ite_mul, add_zero, sub_eq_add_neg, add_assoc]
  ring

/-- Four endpoint differences, with independent choices on the two bonds. -/
theorem perpendicular {i j : Fin d} (hij : i ≠ j) (z : Vec d) :
    score (weight m) i j z = (corr m z + corr m (z - axis j) +
      corr m (z + axis i) + corr m (z - axis j + axis i)) / 4 := by
  have h := ((((moment (m := m) 0 z).add (moment (m := m) 0 (z - axis j))).add
    (moment (m := m) (-axis i) z)).add (moment (m := m) (-axis i) (z - axis j))).div_const 4
  simp only [sub_zero, sub_neg_eq_add] at h
  unfold score
  refine (h.congr_fun fun x ↦ ?_).tsum_eq
  rw [Fintype.sum_option]
  simp [weight, ite_mul, hij, add_zero, sub_eq_add_neg, add_assoc]
  ring


/-- The excess over a one-step translation is only a volume correction. -/
def corner (m : ℕ) [NeZero m] (i j : Fin d) : ℝ := corr m (axis i) + excess m i j

theorem corner_pos (i j : Fin d) : 0 < corner m i j := by
  unfold corner excess
  linarith only [corr_pos (n := m) (d := d), corr_nonneg (n := m) (axis i),
    corr_nonneg (n := m) (axis i + axis j)]

theorem corner_eq {i j k l : Fin d} (h : i ≠ j) (g : k ≠ l) :
    corner m i j = corner m k l := by
  unfold corner excess
  rw [corr_axis_eq i k, corr_diag h g]

theorem at_corner {i j : Fin d} (h : i ≠ j) {z : Vec d} (hz : incident i j z) :
    score (weight m) i j z = corner m i j := by
  rw [perpendicular h, corner, excess]
  rcases hz with rfl | rfl | rfl | rfl
  · rw [zero_sub, zero_add, corr_neg_axis, corr_neg_add h.symm, add_comm (axis j),
      corr_axis_eq j i]
    ring
  · rw [sub_self, zero_add, add_comm (axis j), corr_axis_eq j i]
    ring
  · rw [neg_add_cancel, show -axis i - axis j + axis i = -axis j by abel,
      corr_neg_axis, corr_neg_axis, corr_neg_sub h, corr_axis_eq j i]
    ring
  · rw [show axis j - axis i - axis j = -axis i by abel, sub_add_cancel,
      neg_add_cancel, corr_neg_axis, corr_add_flip h.symm, add_comm (axis j), corr_axis_eq j i]
    ring

theorem disjoint {i j : Fin d} {z : Vec d} (hz : ¬ incident i j z) :
    score (weight m) i j z ≤ corr m (axis i) := by
  have h₀ : z ≠ 0 := fun h ↦ hz (Or.inl h)
  by_cases hij : i = j
  · subst j
    rw [parallel]
    exact corr_le_axis i h₀
  rw [perpendicular hij]
  have h₁ : z - axis j ≠ 0 := fun h ↦ hz (Or.inr (Or.inl (sub_eq_zero.mp h)))
  have h₂ : z + axis i ≠ 0 := fun h ↦ hz (Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))))
  have h₃ : z - axis j + axis i ≠ 0 := by
    intro h
    refine hz (Or.inr (Or.inr (Or.inr ?_)))
    rw [sub_eq_iff_eq_add.mp (eq_neg_of_add_eq_zero_left h)]
    abel
  linarith only [corr_le_axis (n := m) i h₀, corr_le_axis (n := m) i h₁,
    corr_le_axis (n := m) i h₂, corr_le_axis (n := m) i h₃]

/-- Endpoint weights pass all box coefficient tests for every interior
side length and any pair of distinct reference axes. -/
theorem test {i j : Fin d} (h : i ≠ j) :
    Test (m + 1) (weight (d := d) m) none (rigidity d m) (corr m (0 : Vec d))
      (corner m i j) (excess m i j) := by
  refine ⟨support, fun k ↦ (sum_weight k).ge, fun k ↦ (parallel k 0).le, ?_, ?_, ?_⟩
  · intro k z hz
    rw [parallel, corner]
    have he : corr m z = corr m (axis i) := by
      rcases hz with rfl | rfl
      · exact corr_axis_eq k i
      · rw [corr_neg_axis, corr_axis_eq k i]
    rw [he, show ∀ x y : ℝ, x - (x + y) = -y from fun _ _ ↦ by ring,
      abs_neg, abs_of_nonneg (excess_nonneg h)]
  · intro k l hkl z hz
    rw [at_corner hkl hz, corner_eq hkl h]
  · intro k l z hz
    refine (disjoint hz).trans ?_
    rw [corr_axis_eq k i, corner]
    exact le_add_of_nonneg_right (excess_nonneg h)


/-- The local gain multiplier from the common profile. -/
def mean (d m : ℕ) [NeZero d] [NeZero m] : ℝ :=
  rigidity d m ^ 2 / Torus.multiplicity d (m + 1)

theorem mean_pos : 0 < mean d m := by
  have := rigidity_pos (d := d) (n := m)
  unfold mean Torus.multiplicity
  positivity

/-- Local gap threshold on boxes with `m+2` sites per side. -/
def threshold (m : ℕ) [NeZero m] (i j : Fin d) : ℝ :=
  (rigidity d m / (2 * d) + excess m i j) / mean d m

private lemma penalty (i j : Fin d) :
    corr m (0 : Vec d) - corner m i j + 2 * excess m i j =
      rigidity d m / (2 * d) + excess m i j := by
  rw [corner, ← corr_loss i]
  ring

/-- **Endpoint finite-size criterion.** For any dimension at least two,
test all open boxes of side `m+1` bonds and take the stated fraction of
their uniform gap above the threshold. -/
theorem gap {i j : Fin d} (h : i ≠ j) [NeZero L] (hL : 2 * (m + 1) < L)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (P : Bond d L → Module.End ℂ E) (hP : ∀ e, (P e).IsSymmetricProjection)
    (hc : ∀ e f, Separate e f → Commute (P e) (P f))
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hg : ∀ t, ∀ μ : ℂ, Module.End.HasEigenvalue (∑ e ∈ window (m + 1) t, P e) μ →
      μ = 0 ∨ (γ : ℂ) ≤ μ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (∑ e, P e) μ →
      μ = 0 ∨ ((mean d m / corner m i j * (γ - threshold m i j) : ℝ) : ℂ) ≤ μ := by
  have ht := (test (m := m) h).gap (by omega) hL rigidity_nonneg
    (corner_pos i j) (excess_nonneg h) P hP hc hγ hg
  rw [penalty, show rigidity d m ^ 2 / Torus.multiplicity d (m + 1) = mean d m from rfl] at ht
  have he : mean d m / corner m i j * (γ - threshold m i j) =
      (γ * mean d m - (rigidity d m / (2 * d) + excess m i j)) / corner m i j := by
    rw [threshold, div_mul_eq_mul_div, mul_sub, mul_div_cancel₀ _ mean_pos.ne', mul_comm]
  rw [he]
  exact ht

/-- The corner excess is two powers of the side smaller than the main term. -/
theorem tendsto_excess {i j : Fin d} (h : i ≠ j) :
    Tendsto (fun n : ℕ ↦ excess (n + 1) i j / ((n : ℝ) + 2) ^ (d + 2)) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n : ℕ ↦ show (n : ℝ) ≤ n + 2 by linarith) tendsto_natCast_atTop_atTop)
  have hu : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) ^ 2 / (16 * d ^ 2 : ℝ))
      atTop (𝓝 0) := by simpa using (hi.pow 2).div_const (16 * d ^ 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n ↦ div_nonneg (excess_nonneg h) (by positivity)) fun n ↦ ?_
  dsimp
  have hd := NeZero.pos d
  have he : excess (n + 1) i j ≤ ((n : ℝ) + 2) ^ d / (16 * d ^ 2 : ℝ) := by
    apply (excess_le h).trans
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
    push_cast
    linarith
  refine (div_le_div_of_nonneg_right he (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

private lemma scaled (n : ℕ) (i j : Fin d) :
    ((n : ℝ) + 2) ^ 2 * threshold (n + 1) i j =
      (((n : ℝ) + 3) / (n + 2)) ^ (d - 1) *
        (rigidity d (n + 1) / ((n : ℝ) + 2) ^ (d + 2) / (2 * d) +
          excess (n + 1) i j / ((n : ℝ) + 2) ^ (d + 2)) /
        (rigidity d (n + 1) / ((n : ℝ) + 2) ^ (d + 2)) ^ 2 := by
  have hd := NeZero.pos d
  have ht := rigidity_pos (d := d) (n := n + 1)
  have hr : Torus.multiplicity d (n + 1 + 1) = ((n : ℝ) + 2) * (n + 3) ^ (d - 1) := by
    unfold Torus.multiplicity
    push_cast
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring, show (n : ℝ) + 2 + 1 = n + 3 by ring]
  rw [threshold, mean, hr, show d + 2 = d - 1 + 3 by omega, pow_add, div_pow]
  field_simp

/-- **Attainment of the sharp coefficient.** The endpoint test matches the
uniform asymptotic lower bound even against arbitrary signed families. -/
theorem tendsto_threshold {i j : Fin d} (h : i ≠ j) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) ^ 2 * threshold (n + 1) i j)
      atTop (𝓝 (1 / (2 * d * Sine.continuum d))) := by
  have hd := NeZero.pos d
  have ht := Sine.continuum_pos d
  have hi : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n : ℕ ↦ show (n : ℝ) ≤ n + 2 by linarith) tendsto_natCast_atTop_atTop)
  have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3) / (n + 2)) atTop (𝓝 1) := by
    have hx := hi.const_add 1
    rw [add_zero] at hx
    exact hx.congr' (Eventually.of_forall fun n ↦ by field_simp; ring)
  have hdv := Sine.tendsto_rigidity d
  have hb := ((hr.pow (d - 1)).mul
    ((hdv.div_const (2 * d : ℝ)).add (tendsto_excess h))).div (hdv.pow 2) (by positivity)
  rw [one_pow, one_mul, add_zero, show Sine.continuum d / (2 * d) / Sine.continuum d ^ 2 =
    1 / (2 * d * Sine.continuum d) by field_simp] at hb
  exact hb.congr' (Eventually.of_forall fun n ↦ (scaled n i j).symm)

end TNLean.PEPS.BoxWeights.Endpoint

namespace TNLean.PEPS.BoxWeights.Torus

open TNLean.PEPS.BoxWeights.Lattice

variable {d ℓ : ℕ} {α : Type*} [Fintype α] {w : Fin d → Vec d → α → ℝ}
  {a : α} {S q k ε : ℝ}

namespace Test

variable (T : Test ℓ w a S q k ε)

/-- Restriction to the finite indexing used by the lower bound. -/
private def column (b : α) : Weights d (ℓ + 1) where
  w i x := w i (point x) b
  face i x hx := T.support i (point x)
    (fun h ↦ by simpa [point, hx] using (mem_cells.mp h i).1) b

private lemma column_extend (b : α) (i : Fin d) (z : Vec d) :
    extend ((T.column b).w i) z = w i z b := by
  rcases point_or_outside (ℓ + 1) z with ⟨x, rfl⟩ | ⟨j, hj⟩
  · rw [extend_point]; rfl
  · rw [extend_zero_of_outside _ j hj]
    symm
    apply T.support
    intro h
    have := mem_cells.mp h j
    split_ifs at * <;> omega

private lemma column_shift (b : α) (i : Fin d) (x : Box d (ℓ + 1)) :
    (T.column b).w i (shift i x) = w i (point x + axis i) b := by
  rw [← T.column_extend, ← step_front]
  simp only [step, LinearMap.coe_mk, AddHom.coe_mk, ite_true]
  split
  · apply (T.column b).face
    simpa [shift] using ‹x i + 1 = 0›
  · rfl

private lemma column_score (i j : Fin d) (z : Vec d) :
    score w i j z = ∑ b, ∑ x : Box d (ℓ + 1),
      (T.column b).w i x * w j (point x + z) b := by
  let e : Box d (ℓ + 1) ↪ Vec d := ⟨point, point_injective⟩
  rw [score, tsum_eq_sum (s := univ.map e)]
  · rw [sum_map, sum_comm]
    rfl
  · intro x hx
    refine sum_eq_zero fun b _ ↦ mul_eq_zero_of_left ?_ _
    rw [← T.column_extend]
    exact sum_eq_zero fun y _ ↦ ite_eq_right fun he ↦ hx (mem_map.mpr ⟨y, mem_univ _, he⟩)

private lemma column_corner (i j : Fin d) :
    ∑ b, (T.column b).corner i j = score w i j 0 := by
  rw [T.column_score]
  simp only [Weights.corner, add_zero]
  rfl

private lemma column_self (i : Fin d) : ∑ b, (T.column b).self i = score w i i 0 := by
  rw [← T.column_corner]
  simp only [Weights.corner, Weights.self, sq]

private lemma column_along (i : Fin d) : ∑ b, (T.column b).along i = score w i i (axis i) := by
  rw [T.column_score]
  simp only [Weights.along, T.column_shift]

private lemma column_mass (hS : 0 < S) (i : Fin d) :
    S ^ 2 / multiplicity d ℓ ≤ ∑ b, (T.column b).meanCoefficient i := by
  have he : ∑' x, w i x a = ∑ x, (T.column a).w i x := by
    have h := extend_sum ((T.column a).w i) (fun _ ↦ 1)
    simpa only [T.column_extend, mul_one] using h
  refine le_trans ?_ (single_le_sum (f := fun b ↦ (T.column b).meanCoefficient i)
    (fun _ _ ↦ by unfold Weights.meanCoefficient; positivity) (mem_univ a))
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hS.le
    ((T.mass i).trans_eq he) _) (by unfold multiplicity; positivity)

include T in
/-- A finite, explicit lower bound for the threshold of any torus test.
The disjoint-pair hypothesis only enters the spectral upper comparison. -/
theorem lower [NeZero d] (hℓ : 0 < ℓ) (hS : 0 < S) (hε : 0 ≤ ε) :
    continuumBound d ℓ ≤ (ℓ : ℝ) ^ 2 * (q - k + 2 * ε) / (S ^ 2 / multiplicity d ℓ) := by
  have hl (i : Fin d) : ∑ b, ((T.column b).self i - (T.column b).along i)
      ≤ q - k + 2 * ε := by
    rw [sum_sub_distrib, T.column_self, T.column_along]
    have ht := (abs_le.mp (T.parallel i (axis i) (Or.inl rfl))).1
    linarith only [ht, T.self i, hε]
  have hc (i j : Fin d) :
      ∑ b, ((T.column b).self i + (T.column b).self j - 2 * (T.column b).corner i j)
        ≤ 2 * (q - k + 2 * ε) := by
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, T.column_self, T.column_self,
      T.column_corner]
    by_cases he : i = j
    · subst j
      have hp : 0 ≤ ∑ b, ((T.column b).self i - (T.column b).along i) := by
        refine sum_nonneg fun b _ ↦ ?_
        have hh := (T.column b).gradient_sq i
        have hs : 0 ≤ ∑ x, (T.column b).gradient (i, x) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith only [hh, hs]
      linarith only [hp.trans (hl i)]
    · rw [T.corner i j he 0 (Or.inl rfl)]
      linarith only [T.self i, T.self j, hε]
  let i : Fin d := 0
  have hp : 0 < S ^ 2 / multiplicity d ℓ := by unfold multiplicity; positivity
  have hm := T.column_mass hS i
  have hb := (continuumBound_le d ℓ hℓ).trans
    (Weights.torsion_bound_family hℓ T.column hl hc i (hp.trans_le hm))
  exact (le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left hm
    (by unfold continuumBound; positivity)).trans ((le_div_iff₀ (hp.trans_le hm)).mp hb))

end Test


/-- All scaled thresholds of the torus test, allowing arbitrary finite
families of signed, jointly dependent profiles. -/
def thresholds (d ℓ : ℕ) : Set ℝ :=
  {t | ∃ (α : Type) (_ : Fintype α) (w : Fin d → Vec d → α → ℝ)
      (a : α) (S q k ε : ℝ), 0 < S ∧ 0 < k ∧ 0 ≤ ε ∧ Test ℓ w a S q k ε ∧
      t = (ℓ : ℝ) ^ 2 * (q - k + 2 * ε) / (S ^ 2 / multiplicity d ℓ)}

variable [NeZero d]

theorem thresholds_lower (hℓ : 0 < ℓ) {t : ℝ} (h : t ∈ thresholds d ℓ) :
    continuumBound d ℓ ≤ t := by
  obtain ⟨_, _, _, _, _, _, _, _, hS, _, hε, T, rfl⟩ := h
  exact T.lower hℓ hS hε

theorem endpoint_mem {i j : Fin d} (h : i ≠ j) (n : ℕ) :
    ((n : ℝ) + 2) ^ 2 * Endpoint.threshold (n + 1) i j ∈ thresholds d (n + 2) := by
  refine ⟨_, _, _, _, _, _, _, _, rigidity_pos, Endpoint.corner_pos i j, excess_nonneg h,
    Endpoint.test (m := n + 1) h, ?_⟩
  rw [Endpoint.penalty, Endpoint.threshold, Endpoint.mean, ← mul_div_assoc]
  push_cast
  rfl

/-- **Optimal leading coefficient of the torus comparison.** The infimum
is over the very tests admitted by `Test.gap`, including every disjoint
pair constraint, with no bound on the number of squares per translate. -/
theorem tendsto_optimum (hd : 2 ≤ d) :
    Tendsto (fun ℓ ↦ sInf (thresholds d ℓ)) atTop
      (𝓝 (1 / (2 * d * Sine.continuum d))) := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have h : i ≠ j := fun he ↦ Nat.zero_ne_one (congrArg Fin.val he)
  rw [← tendsto_add_atTop_iff_nat 2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((tendsto_add_atTop_iff_nat 2).mpr (tendsto_continuumBound d))
    (Endpoint.tendsto_threshold h) (fun n ↦ ?_) (fun n ↦ ?_)
  · exact le_csInf ⟨_, endpoint_mem h n⟩ fun _ hx ↦ thresholds_lower (by omega) hx
  · exact csInf_le ⟨_, fun _ hx ↦ thresholds_lower (by omega) hx⟩ (endpoint_mem h n)

end TNLean.PEPS.BoxWeights.Torus
