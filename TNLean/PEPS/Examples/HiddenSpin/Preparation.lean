/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.HiddenSpin.Decoder
public import QICLean.Circuit.Geometry.Graph
public import QICLean.Circuit.Model.Approximate
import QICLean.Algebra.Kronecker.KroneckerFactorPositivity
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra

/-!
# Preparation of a hidden-spin PEPS by local channels

A preparation in depth `T` from a product input implies a bound on all bounded hidden tests on
two regions at distance greater than `2T`. The bound is in full trace norm and permits ancillas
and discarding, in the unbranched local-channel model of `QuantumCircuit.IsApproxConversion`.
-/

@[expose] public section

noncomputable section

open ManyBody Matrix QuantumCircuit
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace TNLean.PEPS.HiddenSpin

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q d : ℕ} {α : Type*} [Fintype α]
  (L : (v : V) → (IncidentEdge G v → Fin q) ≃ Fin d)
  (w : (v : V) → (IncidentEdge G v → Fin q) → α → ℝ)

/-- The pure state divided by its squared norm, the hidden partition function. -/
def density : Matrix (V → Fin d) (V → Fin d) ℂ :=
  let ψ := stateCoeff (tensor L w)
  ((∑ s, hiddenWeight w s : ℝ) : ℂ)⁻¹ • vecMulVec ψ (star ψ)

variable [Nonempty α] {w} (hw : ∀ v t a, 0 < w v t a)

include hw in
/-- Expectation of a decoded diagonal observable in the normalized pure state. -/
theorem trace_density_decode (f : (V → α) → ℝ) :
    (density L w * diagonal (fun σ ↦ (decode L w f σ : ℂ))).trace =
      (((∑ s, hiddenWeight w s * f s) / (∑ s, hiddenWeight w s) : ℝ) : ℂ) := by
  rw [← decode_moment L hw f, Complex.ofReal_div, div_eq_inv_mul]
  rw [density, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace, diag_apply,
    mul_diagonal, vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_sum, Complex.ofReal_mul]

variable [NeZero q] {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {ρ : (v : V) → Matrix (X v) (X v) ℂ} {ε : ℝ} {T : ℕ}

include hw in
/-- **Local-channel obstruction.** For two centered hidden observables of absolute value at
most one, supported at distance greater than twice the depth, their correlation is bounded
by `ε (3 + ε)`. The model uses a product input and full trace-norm error `ε`. -/
theorem correlation_le_of_preparation {A B : Finset V} (hsep : IsGraphSeparated G A B (2 * T))
    {f g : (V → α) → ℝ} (hf : DependsOn f A) (hg : DependsOn g B)
    (hf1 : ∀ s, |f s| ≤ 1) (hg1 : ∀ s, |g s| ≤ 1)
    (hf0 : (∑ s, hiddenWeight w s * f s) = 0) (hg0 : (∑ s, hiddenWeight w s * g s) = 0)
    (hp : ∀ v, (ρ v).PosSemidef) (ht : ∀ v, (ρ v).trace = 1) (hε : 0 ≤ ε)
    (hc : IsApproxConversion (Geometry.graph G) T ε (piKronecker ρ) (density L w)) :
    (∑ s, hiddenWeight w s * (f s * g s)) ≤ ε * (3 + ε) * ∑ s, hiddenWeight w s := by
  have hdis : Disjoint A B := Finset.disjoint_left.mpr fun v ha hb ↦ by
    simpa using hsep v ha v hb
  let D (u : (V → α) → ℝ) := diagonal fun σ ↦ (decode L w u σ : ℂ)
  have hs {u : (V → α) → ℝ} {U : Finset V} (hu : DependsOn u U) :
      D u ∈ supportedOperators (fun _ : V ↦ Fin d) U :=
    diagonal_mem_supportedOperators fun _ _ h ↦ congrArg Complex.ofReal (decode_dependsOn L hw hu h)
  have hn {u : (V → α) → ℝ} (hu : ∀ s, |u s| ≤ 1) : ‖D u‖ ≤ 1 := by
    simp only [D, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun σ ↦ by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_decode_le_one L hw hu σ
  have he : D f * D g = D (fun s ↦ f s * g s) := by
    simp only [D, Matrix.diagonal_mul_diagonal, decode_mul L hw hf hg hdis, Complex.ofReal_mul]
  have hρ : traceNorm (piKronecker ρ) = 1 := by
    rw [traceNorm_eq_re_trace_of_posSemidef (PosSemidef.piKronecker hp)]
    simp [trace_piKronecker, ht]
  have hb := hc.norm_trace_mul_mul_sub_le Geometry.graph_cost_pos ht
    (Geometry.disjoint_iterate_neighbourhood_graph hsep) (hs hf) (hs hg)
  rw [hρ, he] at hb
  simp only [D, trace_density_decode L hw, hf0, hg0, zero_div, Complex.ofReal_zero,
    zero_mul, sub_zero, Complex.norm_real, Real.norm_eq_abs] at hb
  have hz : 0 < ∑ s, hiddenWeight w s :=
    Finset.sum_pos (fun _ _ ↦ Finset.sum_pos (fun _ _ ↦
      Finset.prod_pos fun _ _ ↦ hw _ _ _) Finset.univ_nonempty) Finset.univ_nonempty
  refine (div_le_iff₀ hz).mp ((le_abs_self _).trans (hb.trans ?_))
  have hfn := hn hf1
  have hgn := hn hg1
  norm_num only [show (1 : ℝ) + 2 * 1 = 3 by norm_num]
  exact (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (by positivity) hgn).trans (mul_le_of_le_one_right hε hfn))
    (by positivity))

/-- Saturation at the two endpoints of `[-1,1]`, with slope `1/t` inside `[-t,t]`. -/
def clip (t x : ℝ) : ℝ := x / max t |x|

lemma clip_neg (t x : ℝ) : clip t (-x) = -clip t x := by simp [clip, neg_div]

lemma abs_clip_le_one {t : ℝ} (ht : 0 < t) (x : ℝ) : |clip t x| ≤ 1 := by
  have hm := ht.trans_le (le_max_left t |x|)
  rw [clip, abs_div, abs_of_pos hm, div_le_one hm]
  exact le_max_right _ _

/-- The loss of a cross moment under clipping can be paid for with fourth moments. -/
lemma cross_le_clip {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    2 * t ^ 2 * (x * y) ≤ x ^ 4 + y ^ 4 + 2 * t ^ 4 * (clip t x * clip t y) := by
  let m (z : ℝ) := max t |z|
  have hm (z) : t ≤ m z := le_max_left _ _
  have hid (z) : clip t z * m z = z := div_mul_cancel₀ _ (ht.trans_le (hm z)).ne'
  have hb (z) : t ^ 2 * m z ^ 2 ≤ t ^ 4 + z ^ 4 := by
    unfold m
    rcases le_total t |z| with h | h
    · rw [max_eq_right h, sq_abs]
      nlinarith only [sq_nonneg (t ^ 2 - z ^ 2), sq_nonneg (t * z)]
    · rw [max_eq_left h]
      nlinarith only [sq_nonneg (z ^ 2)]
  have he : clip t x * clip t y ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_clip_le_one ht y)).trans
      (abs_clip_le_one ht x)
  have hp : 0 ≤ m x * m y - t ^ 2 := by
    rw [sq]
    exact sub_nonneg.mpr (mul_le_mul (hm x) (hm y) ht.le (ht.le.trans (hm x)))
  have hb' : 2 * t ^ 2 * (m x * m y - t ^ 2) ≤ x ^ 4 + y ^ 4 := by
    nlinarith only [hb x, hb y, sq_nonneg (t * m x - t * m y)]
  calc
    _ = 2 * t ^ 2 * (m x * m y - t ^ 2) * (clip t x * clip t y) +
        2 * t ^ 4 * (clip t x * clip t y) := by
      conv_lhs => rw [← hid x, ← hid y]
      ring
    _ ≤ _ := add_le_add (le_trans (mul_le_of_le_one_right (by positivity) he) hb') le_rfl

include hw in
/-- **Robust obstruction.** For hidden block observables with centered clips, a positive
cross moment and bounded fourth moments force a positive error at depth less than half
the distance between the blocks. Here `M` bounds the sum of the two fourth moments. -/
theorem fourth_moment_bound_of_preparation {A B : Finset V}
    (hsep : IsGraphSeparated G A B (2 * T)) {t κ M : ℝ} (ht : 0 < t)
    {f g : (V → α) → ℝ} (hf : DependsOn f A) (hg : DependsOn g B)
    (hf0 : (∑ s, hiddenWeight w s * clip t (f s)) = 0)
    (hg0 : (∑ s, hiddenWeight w s * clip t (g s)) = 0)
    (hcross : κ * (∑ s, hiddenWeight w s) ≤ ∑ s, hiddenWeight w s * (f s * g s))
    (hfour : (∑ s, hiddenWeight w s * (f s ^ 4 + g s ^ 4)) ≤ M * ∑ s, hiddenWeight w s)
    (hp : ∀ v, (ρ v).PosSemidef) (htr : ∀ v, (ρ v).trace = 1) (hε : 0 ≤ ε)
    (hc : IsApproxConversion (Geometry.graph G) T ε (piKronecker ρ) (density L w)) :
    2 * t ^ 2 * κ ≤ M + 2 * t ^ 4 * (ε * (3 + ε)) := by
  have h := correlation_le_of_preparation L hw hsep
    (f := fun s ↦ clip t (f s)) (g := fun s ↦ clip t (g s))
    (fun _ _ h ↦ congrArg _ (hf h)) (fun _ _ h ↦ congrArg _ (hg h))
    (fun _ ↦ abs_clip_le_one ht _) (fun _ ↦ abs_clip_le_one ht _) hf0 hg0 hp htr hε hc
  have hw' (s) : 0 < hiddenWeight w s := Finset.sum_pos (fun _ _ ↦
    Finset.prod_pos fun _ _ ↦ hw _ _ _) Finset.univ_nonempty
  have hz := Finset.sum_pos (s := Finset.univ) (fun s _ ↦ hw' s) Finset.univ_nonempty
  apply le_of_mul_le_mul_right _ hz
  rw [mul_assoc, add_mul, mul_assoc (2 * t ^ 4)]
  refine (mul_le_mul_of_nonneg_left hcross (by positivity)).trans (le_trans ?_
    (add_le_add hfour (mul_le_mul_of_nonneg_left h (by positivity))))
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [mul_left_comm, mul_left_comm (2 * t ^ 4), ← mul_add]
  exact mul_le_mul_of_nonneg_left (cross_le_clip ht _ _) (hw' s).le

end TNLean.PEPS.HiddenSpin
