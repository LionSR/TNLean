/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.ChargeThermal
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A spectral obstruction to common invariant circle fields

At an irrational radius only two momentum values per winding can be
exceptional for Virasoro decomposition. For any product distribution the
exceptional mass is bounded by twice the largest momentum probability.
Hence a sector carrying a positive fraction of the hot thermal trace
detects a regular primary. Just one matched pair of its chiral weights
forces the radii to have rational ratio or rational product.

See the circle defect classification for TNLean #11725 for the
cycle exchange and representation theory inputs.
-/

@[expose] public section

noncomputable section

namespace ChargeSpectrum.Circle

open Filter Topology

variable {R S : ℝ}

/-- Chiral momentum, with sign chosen by the winding argument. -/
def momentum (R : ℝ) (m w : ℤ) : ℝ := m / R + w * R

/-- Both chiral Fock spaces avoid the degenerate Virasoro weights. -/
def Regular (R : ℝ) (x : ℤ × ℤ) : Prop :=
  (∀ k : ℤ, momentum R x.1 x.2 ≠ k) ∧ (∀ k : ℤ, momentum R x.1 (-x.2) ≠ k)

/-- The two primary weights agree. The common factor one quarter cancels. -/
def SameWeights (R S : ℝ) (x y : ℤ × ℤ) : Prop :=
  momentum R x.1 x.2 ^ 2 = momentum S y.1 y.2 ^ 2 ∧
  momentum R x.1 (-x.2) ^ 2 = momentum S y.1 (-y.2) ^ 2

private theorem two_signs {a b c d : ℝ}
    (hp : (a + b) ^ 2 = (c + d) ^ 2) (hm : (a - b) ^ 2 = (c - d) ^ 2) :
    (a ^ 2 = c ^ 2 ∧ b ^ 2 = d ^ 2) ∨ (a ^ 2 = d ^ 2 ∧ b ^ 2 = c ^ 2) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp with hp | hp <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hm with hm | hm
  · left
    exact ⟨congrArg (· ^ 2) (show a = c by linarith),
      congrArg (· ^ 2) (show b = d by linarith)⟩
  · right
    exact ⟨congrArg (· ^ 2) (show a = d by linarith),
      congrArg (· ^ 2) (show b = c by linarith)⟩
  · right
    constructor <;> apply sq_eq_sq_iff_eq_or_eq_neg.mpr <;> right <;> linarith
  · left
    constructor <;> apply sq_eq_sq_iff_eq_or_eq_neg.mpr <;> right <;> linarith

private theorem charge_zero {a b : ℝ} {m n : ℤ} (hb : b ≠ 0)
    (irr : Irrational (a / b)) (eq : (m * a) ^ 2 = (n * b) ^ 2) : m = 0 := by
  by_contra hn
  have hm := irr.intCast_mul hn
  rw [← mul_div_assoc] at hm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h | h
  · exact hm.ne_int n ((div_eq_iff hb).mpr h)
  · apply hm.ne_int (-n)
    rw [div_eq_iff hb, Int.cast_neg, neg_mul]
    exact h

/-- A single regular primary determines the rational orbit of a radius,
even without identifying the signs of the currents. -/
theorem SameWeights.rational_relation {x y : ℤ × ℤ} (h : SameWeights R S x y)
    (reg : Regular R x) (hS : S ≠ 0) :
    ¬ Irrational (S / R) ∨ ¬ Irrational (S * R) := by
  by_contra! bad
  obtain ⟨h₁, h₂⟩ := bad
  have h₁' : Irrational (R / S) := by simpa using h₁.inv
  have h₂' : Irrational (R⁻¹ / S) := by
    simpa [div_eq_mul_inv, mul_comm] using h₂.inv
  have hr : Irrational (R⁻¹ / S⁻¹) := by
    simpa [div_eq_mul_inv, mul_comm] using h₁
  have hp : Irrational (R / S⁻¹) := by simpa [mul_comm] using h₂
  unfold SameWeights momentum at h
  simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg, div_eq_mul_inv] at h
  have zero : x.1 = 0 ∧ x.2 = 0 := by
    rcases two_signs h.1 h.2 with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · exact ⟨charge_zero (inv_ne_zero hS) hr h₃, charge_zero hS h₁' h₄⟩
    · exact ⟨charge_zero hS h₂' h₃, charge_zero (inv_ne_zero hS) hp h₄⟩
  exact reg.1 0 (by simp [momentum, zero.1, zero.2])

private theorem regular_pure (hR : Irrational R) {m : ℤ} (hm : m ≠ 0) :
    Regular R (m, 0) := by
  simpa [Regular, momentum] using (hR.intCast_div hm).ne_int

/-- Conversely a rational ratio or product gives a common regular pair
when the first radius is irrational. Pure momentum suffices. -/
theorem exists_regular_iff (hR : Irrational R) (hS : S ≠ 0) :
    (∃ x y, Regular R x ∧ SameWeights R S x y) ↔
      ¬ Irrational (S / R) ∨ ¬ Irrational (S * R) := by
  refine ⟨fun ⟨_, _, reg, h⟩ ↦ h.rational_relation reg hS, ?_⟩
  have hR' := hR.ne_zero
  rintro (h | h)
  · rw [irrational_iff_ne_rational] at h
    push Not at h
    obtain ⟨p, q, hq, ratio⟩ := h
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    have eq : (q : ℝ) / R = p / S := by
      field_simp at ratio ⊢
      linarith
    exact ⟨(q, 0), (p, 0), regular_pure hR hq, by simp [SameWeights, momentum, eq]⟩
  · rw [irrational_iff_ne_rational] at h
    push Not at h
    obtain ⟨p, q, hq, prod⟩ := h
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    have hp : p ≠ 0 := by
      rintro rfl
      exact mul_ne_zero hS hR' (by simpa using prod)
    have eq : (p : ℝ) / R = q * S := by
      field_simp at prod ⊢
      linarith
    exact ⟨(p, 0), (0, q), regular_pure hR hp, by simp [SameWeights, momentum, eq]⟩

private theorem avoid_one (hR : Irrational R) (w : ℤ) :
    ∃ u : ℤ, ∀ m : ℤ, m ≠ u → ∀ k : ℤ, momentum R m w ≠ k := by
  by_cases h : ∃ u k : ℤ, momentum R u w = k
  · obtain ⟨u, j, hu⟩ := h
    refine ⟨u, fun m hm k hk ↦ ?_⟩
    apply (hR.intCast_div (sub_ne_zero.mpr hm)).ne_int (k - j)
    unfold momentum at hu hk
    rw [Int.cast_sub, Int.cast_sub, sub_div]
    linarith
  · exact ⟨0, fun m _ k hk ↦ h ⟨m, k, hk⟩⟩

/-- Per winding there are at most two exceptional momenta, with
no genericity hypothesis beyond irrationality. -/
theorem regular_except_two (hR : Irrational R) (w : ℤ) :
    ∃ u v : ℤ, ∀ m : ℤ, m ≠ u → m ≠ v → Regular R (m, w) := by
  obtain ⟨u, hu⟩ := avoid_one hR w
  obtain ⟨v, hv⟩ := avoid_one hR (-w)
  exact ⟨u, v, fun m hm hn ↦ ⟨hu m hm, hv m hn⟩⟩

private theorem row_bound (hR : Irrational R) (w : ℤ) {p : ℤ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (bound : ∀ m, p m ≤ c)
    (support : ∀ m, Regular R (m, w) → p m = 0) :
    (∑' m, p m) ≤ 2 * c := by
  obtain ⟨u, v, reg⟩ := regular_except_two hR w
  let f (a m : ℤ) := if m = a then c else (0 : ℝ)
  have small (a : ℤ) : Summable (f a) :=
    summable_of_ne_finset_zero (s := {a}) fun m hm ↦ by
      simp only [Finset.mem_singleton] at hm
      simp [f, hm]
  have total (a : ℤ) : (∑' m, f a m) = c := by simp [f]
  have fin : Summable p :=
    summable_of_ne_finset_zero (s := {u, v}) fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact support m (reg m hm.1 hm.2)
  have dom (m : ℤ) : p m ≤ f u m + f v m := by
    by_cases hu : m = u
    · simp only [f, ite_eq_left hu]
      exact (bound m).trans (le_add_of_nonneg_right (by split <;> simp [hc]))
    by_cases hv : m = v
    · simpa only [f, ite_eq_right hu, ite_eq_left hv, zero_add] using bound m
    simp [f, hu, hv, support m (reg m hu hv)]
  have le := fin.tsum_le_tsum dom ((small u).add (small v))
  rwa [(small u).tsum_add (small v), total u, total v, ← two_mul] at le

/-- A finite temperature bound for any contribution supported on
exceptional charges. The envelope can be a winding distribution
multiplied by the largest single momentum probability. -/
theorem exceptional_mass_le (hR : Irrational R) {p : ℤ × ℤ → ℝ} {b : ℤ → ℝ}
    (hp : Summable p) (hb : Summable b) (pos : 0 ≤ b)
    (bound : ∀ x, p x ≤ b x.2)
    (support : ∀ x, Regular R x → p x = 0) :
    (∑' x, p x) ≤ 2 * ∑' w, b w := by
  have hs := hp.prod_symm
  rw [← Equiv.tsum_eq (Equiv.prodComm ℤ ℤ) p]
  change (∑' x : ℤ × ℤ, p x.swap) ≤ _
  rw [hs.tsum_prod, ← tsum_mul_left]
  exact hs.prod.tsum_le_tsum (fun w ↦
    row_bound hR w (pos w) (fun m ↦ bound (m, w)) (fun m ↦ support (m, w))) (hb.mul_left 2)

/-- Spectral obstruction for invariant fields. The sector trace can
be split by taking diagonal blocks without assuming charge conservation.
At just one temperature, the displayed lower bound forces a rational
relation between the radii. -/
theorem rational_relation_of_thermal_weight (hR : Irrational R) (hS : S ≠ 0)
    {p : ℤ × ℤ → ℝ} {b : ℤ → ℝ} (hp : Summable p) (hb : Summable b)
    (pos : 0 ≤ b) (bound : ∀ x, p x ≤ b x.2)
    (mass : 2 * (∑' w, b w) < ∑' x, p x)
    (matchCharge : ∀ x, Regular R x → p x ≠ 0 → ∃ y, SameWeights R S x y) :
    ¬ Irrational (S / R) ∨ ¬ Irrational (S * R) := by
  by_contra h
  apply mass.not_ge
  apply exceptional_mass_le hR hp hb pos bound
  intro x reg
  by_contra hx
  obtain ⟨y, hy⟩ := matchCharge x reg hx
  exact h (hy.rational_relation reg hS)

/-- Vanishing hot mass for an arbitrary exceptional part, using a
summable envelope on winding rows whose sum tends to zero. -/
theorem tendsto_exceptional_zero (hR : Irrational R) {p : ℕ → ℤ × ℤ → ℝ}
    {b : ℕ → ℤ → ℝ} (hp : ∀ n, Summable (p n)) (hb : ∀ n, Summable (b n))
    (pos : 0 ≤ p) (bound : ∀ n x, p n x ≤ b n x.2)
    (support : ∀ n x, Regular R x → p n x = 0)
    (small : Tendsto (fun n ↦ ∑' w, b n w) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑' x, p n x) atTop (𝓝 0) := by
  have upper := small.const_mul 2
  rw [mul_zero] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun n ↦ tsum_nonneg (pos n)) fun n ↦ ?_
  exact exceptional_mass_le hR (hp n) (hb n)
    (fun w ↦ (pos n (0, w)).trans (bound n (0, w))) (bound n) (support n)

open MeasureTheory

/-- Thermal detection for an irrational source radius. Assume bounded
positive probes on the regular charges, a self-overlap tending to one
and vanishing two-line traces for distinct simples. Only a common
upper bound on the exceptional errors is required. The coefficient
weights may absorb the inverse lattice index of each comparison. -/
theorem exists_match_of_sewing {T I : Type*} [TopologicalSpace T]
    [MeasurableSpace T] [BorelSpace T] [CompactSpace T] [T2Space T] [Fintype I]
    (hR : Irrational R)
    (χ : I → ℤ × ℤ → T → ℂ) (c : I → ℤ × ℤ → ℂ) (w : I → ℕ → ℤ × ℤ → ℝ)
    (matchAt : I → T → Prop)
    (probe : ∀ i, IsPositiveProbe (χ i) (c i))
    (summable : ∀ i n, Summable fun x ↦ ‖w i n x‖ * ‖c i x‖)
    (norm : ∀ i, ∃ B : ℝ, ∀ n t, ‖thermalProbe (χ i) (c i) (w i n) t‖ ≤ B)
    (p : ℕ → ℤ × ℤ → ℝ) (b : ℕ → ℤ → ℝ)
    (hp : ∀ n, Summable (p n)) (hb : ∀ n, Summable (b n))
    (pos : 0 ≤ p) (bound : ∀ n x, p n x ≤ b n x.2)
    (support : ∀ n x, Regular R x → p n x = 0)
    (small : Tendsto (fun n ↦ ∑' a, b n a) atTop (𝓝 0))
    (sewing : ∀ i t, ¬matchAt i t → ∃ trace : ℕ → ℝ,
      Tendsto trace atTop (𝓝 0) ∧ ∀ n,
        ‖thermalProbe (χ i) (c i) (w i n) t‖ ≤ trace n + ∑' x, p n x)
    (self : ℕ → ℝ) (simple : Tendsto self atTop (𝓝 1))
    (lower : ∀ n, self n ≤ (∑ i, ∑' x, w i n x * ‖c i x‖ ^ 2) + ∑' x, p n x) :
    ∃ i t, matchAt i t := by
  have rem := tendsto_exceptional_zero hR hp hb pos bound support small
  apply IsPositiveProbe.exists_match χ c w matchAt probe summable norm
  · intro i t distinct
    obtain ⟨f, vanishes, le⟩ := sewing i t distinct
    have upper := vanishes.add rem
    rw [add_zero] at upper
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
      (fun _ ↦ norm_nonneg _) le
  · intro zero
    have bad := le_of_tendsto_of_tendsto simple (zero.add rem) (Eventually.of_forall lower)
    norm_num at bad

end ChargeSpectrum.Circle

end
