/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Spectral.Gap.EigenvalueGap
import QICLean.Spectral.Gap.WeightedPositiveKernel
import QICLean.Analysis.Projection.Geometry
import QICLean.Algebra.Hermitian.OrthogonalProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A weighted finite-size criterion with arbitrary test regions

The box comparison of Lemm and Xiang (arXiv:2112.07756) and Tan, Zhang and
Liao (arXiv:2612.35848) uses translated copies of one product profile. Here
the windows, their gaps, the real weights within them, and even the number
of weighted sums per window can vary. There is no product assumption.
The local estimate is a completion of a square with a free real parameter.
In particular a second test with signed coefficients can be used just to
adjust pair coefficients, without demanding a separate local gap.
-/

@[expose] public section

noncomputable section

open Finset
open scoped InnerProductSpace ComplexOrder

namespace TNLean.PEPS.BoxComparison

variable {ι β E : Type*} [Fintype ι] [Fintype β] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

/-- Coefficient of an ordered pair of terms in the sum of weighted squares. -/
def coefficient (w : β → ι → ℝ) (i j : ι) : ℝ := ∑ b, w b i * w b j

omit [Fintype ι] in
theorem coefficient_comm (w : β → ι → ℝ) (i j : ι) :
    coefficient w i j = coefficient w j i :=
  sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma re_left (s : ℝ) (x y : E) :
    RCLike.re ⟪(s : ℂ) • x, y⟫_ℂ = s * RCLike.re ⟪x, y⟫_ℂ := by
  rw [inner_smul_left, Complex.conj_ofReal]
  simp

private lemma re_right (s : ℝ) (x y : E) :
    RCLike.re ⟪x, (s : ℂ) • y⟫_ℂ = s * RCLike.re ⟪x, y⟫_ℂ := by
  rw [inner_smul_right]
  simp

omit [Fintype ι] in
private lemma energy (P : ι → Module.End ℂ E)
    (hP : ∀ i, (P i).IsSymmetricProjection) (s : Finset ι) (v : E) :
    RCLike.re ⟪v, (∑ i ∈ s, P i) v⟫_ℂ = ∑ i ∈ s, ‖P i v‖ ^ 2 := by
  rw [LinearMap.sum_apply, inner_sum, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), (hP i).isSymmetric,
    LinearMap.IsIdempotentElem.apply_apply (hP i).isIdempotentElem]

private lemma weighted_norm (w : β → ι → ℝ) (x : ι → E) :
    ∑ b, ‖∑ i, (w b i : ℂ) • x i‖ ^ 2 =
      ∑ i, ∑ j, coefficient w i j * RCLike.re ⟪x i, x j⟫_ℂ := by
  simp_rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, inner_sum, map_sum]
  simp only [re_left, re_right, coefficient, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun b _ ↦ ?_
  ring

variable [DecidableEq ι]

/-- Contribution of a weighted square to the lower bound. The weight must
vanish outside the test region. A shift `s = 0` yields zero contribution. -/
def gain (D : Finset ι) (γ s : ℝ) (w : ι → ℝ) (i : ι) : ℝ :=
  γ * (2 * s * w i - if i ∈ D then s ^ 2 else 0)

variable [FiniteDimensional ℂ E]

/-- Complete the square against the projection off the local kernel. -/
theorem local_sq (P : ι → Module.End ℂ E) (hP : ∀ i, (P i).IsSymmetricProjection)
    (D : Finset ι) (w : ι → ℝ) (hw : ∀ i, i ∉ D → w i = 0) {γ : ℝ} (hγ : 0 ≤ γ)
    (hg : ∀ μ : ℂ, Module.End.HasEigenvalue (∑ i ∈ D, P i) μ → μ = 0 ∨ (γ : ℂ) ≤ μ)
    (s : ℝ) (v : E) :
    ∑ i, gain D γ s w i * ‖P i v‖ ^ 2 ≤ ‖∑ i, (w i : ℂ) • P i v‖ ^ 2 := by
  let H := ∑ i ∈ D, P i
  let y := (LinearMap.ker H).starProjection v
  let u := v - y
  have hp : H.IsPositive := LinearMap.isPositive_sum _ fun i _ ↦ (hP i).isPositive
  have hy : H y = 0 := LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem _ _)
  have hz : ∀ i ∈ D, P i y = 0 := by
    have h := energy P hP D y
    change RCLike.re ⟪y, H y⟫_ℂ = _ at h
    rw [hy, inner_zero_right, map_zero] at h
    intro i hi
    have e := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖P j y‖)).mp h.symm i hi
    simpa using e
  have hlocal : γ * ‖u‖ ^ 2 ≤ ∑ i ∈ D, ‖P i v‖ ^ 2 := by
    refine (hp.isSymmetric.mul_norm_sq_le_re_inner_of_forall_hasEigenvalue hg
      (Submodule.sub_starProjection_mem_orthogonal v)).trans_eq ?_
    rw [← energy P hP]
    change RCLike.re ⟪v - y, H (v - y)⟫_ℂ = RCLike.re ⟪v, H v⟫_ℂ
    rw [map_sub, hy, sub_zero, inner_sub_left, ← hp.isSymmetric y, hy,
      inner_zero_left, sub_zero]
  let z := ∑ i, (w i : ℂ) • P i v
  have he : RCLike.re ⟪u, z⟫_ℂ = ∑ i, w i * ‖P i v‖ ^ 2 := by
    simp only [z, inner_sum, map_sum, re_right]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ D
    · rw [← (hP i).isSymmetric, show P i u = P i v by simp [u, hz i hi],
        ← inner_self_eq_norm_sq (𝕜 := ℂ), ← (hP i).isSymmetric (P i v) v,
        LinearMap.IsIdempotentElem.apply_apply (hP i).isIdempotentElem]
    · simp [hw i hi]
  have hsq := sq_nonneg ‖((γ * s : ℝ) : ℂ) • u - z‖
  rw [norm_sub_sq (𝕜 := ℂ), norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, re_left, he] at hsq
  have hsub := mul_le_mul_of_nonneg_left hlocal (mul_nonneg hγ (sq_nonneg s))
  have hterm : ∑ i, gain D γ s w i * ‖P i v‖ ^ 2 =
      γ * (2 * s * (∑ i, w i * ‖P i v‖ ^ 2) - s ^ 2 * ∑ i ∈ D, ‖P i v‖ ^ 2) := by
    simp only [gain, mul_assoc, sub_mul, ite_mul, zero_mul, ← sum_filter,
      sum_sub_distrib, ← mul_sum]
    rw [show univ.filter (· ∈ D) = D by ext; simp]
  rw [hterm]
  change _ ≤ ‖z‖ ^ 2
  linarith only [hsq, hsub]


omit [FiniteDimensional ℂ E] [DecidableEq ι] [Fintype ι] in
private lemma pair_bound (P : ι → Module.End ℂ E) (hP : ∀ i, (P i).IsSymmetricProjection)
    (v : E) (i j : ι) (c k a : ℝ)
    (ha : (i = j ∧ c - k ≤ a) ∨
      (Commute (P i) (P j) ∧ c ≤ k ∧ 0 ≤ a) ∨ |c - k| ≤ a) :
    c * RCLike.re ⟪P i v, P j v⟫_ℂ ≤
      k * RCLike.re ⟪P i v, P j v⟫_ℂ +
      (a * ‖P i v‖ ^ 2 + a * ‖P j v‖ ^ 2) / 2 := by
  rcases ha with ⟨rfl, ha⟩ | ⟨hc, hck, ha⟩ | ha
  · rw [inner_self_eq_norm_sq]
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖P i v‖)]
  · have h := (hP i).re_inner_apply_apply_nonneg_of_commute (hP j)
      (fun x ↦ LinearMap.congr_fun hc.eq x) v
    exact (mul_le_mul_of_nonneg_right hck h).trans (le_add_of_nonneg_right (by positivity))
  · have hinner : |RCLike.re ⟪P i v, P j v⟫_ℂ| ≤
        (‖P i v‖ ^ 2 + ‖P j v‖ ^ 2) / 2 := by
      have hm := sq_nonneg ‖P i v - P j v‖
      have hp := sq_nonneg ‖P i v + P j v‖
      rw [norm_sub_sq (𝕜 := ℂ)] at hm
      rw [norm_add_sq (𝕜 := ℂ)] at hp
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h := mul_le_mul ha hinner (abs_nonneg _) ((abs_nonneg _).trans ha)
    rw [← abs_mul] at h
    linarith only [(le_abs_self _).trans h]

omit [FiniteDimensional ℂ E] [DecidableEq ι] in
/-- Upper estimate from the coefficients of ordered pairs. A commuting
pair needs no payment if its coefficient is at most the reference `k`. -/
theorem upper (P : ι → Module.End ℂ E) (hP : ∀ i, (P i).IsSymmetricProjection)
    (w : β → ι → ℝ) (k : ℝ) (a : ι → ι → ℝ) (hs : ∀ i j, a i j = a j i)
    (ha : ∀ i j, (i = j ∧ coefficient w i j - k ≤ a i j) ∨
      (Commute (P i) (P j) ∧ coefficient w i j ≤ k ∧ 0 ≤ a i j) ∨
      |coefficient w i j - k| ≤ a i j)
    (v : E) :
    ∑ b, ‖∑ i, (w b i : ℂ) • P i v‖ ^ 2 ≤
      k * ‖(∑ i, P i) v‖ ^ 2 + ∑ i, (∑ j, a i j) * ‖P i v‖ ^ 2 := by
  rw [weighted_norm w (fun i ↦ P i v)]
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
    pair_bound P hP v i j _ _ _ (ha i j)).trans_eq ?_
  have hsym : ∑ i, ∑ j, a i j * ‖P j v‖ ^ 2 = ∑ i, ∑ j, a i j * ‖P i v‖ ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hs]
  rw [LinearMap.sum_apply, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  simp only [sum_add_distrib, ← sum_div, ← mul_sum, sum_mul, hsym, ← map_sum, ← inner_sum,
    ← sum_inner]
  ring


omit [FiniteDimensional ℂ E] [DecidableEq ι] in
private lemma spectral (P : ι → Module.End ℂ E) (hP : ∀ i, (P i).IsSymmetricProjection)
    {k δ : ℝ} (hk : 0 < k)
    (h : ∀ v, k * δ * ∑ i, ‖P i v‖ ^ 2 ≤ k * ‖(∑ i, P i) v‖ ^ 2) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (∑ i, P i) μ → μ = 0 ∨ (δ : ℂ) ≤ μ := by
  let H := ∑ i, P i
  have hs : H.IsSymmetric :=
    (LinearMap.isPositive_sum _ fun i _ ↦ (hP i).isPositive).isSymmetric
  intro μ hμ
  by_cases hzero : μ = 0
  · exact Or.inl hzero
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hreal : μ.im = 0 := Complex.conj_eq_iff_im.mp (hs.conj_eigenvalue_eq_self hμ)
  have he : ‖H v‖ ^ 2 = μ.re * ∑ i, ‖P i v‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hs, ← energy P hP]
    have hh : H (H v) = μ • H v := by
      rw [show H v = μ • v from hv.apply_eq_smul, map_smul, hv.apply_eq_smul]
    rw [hh, inner_smul_right]
    simp only [RCLike.re_eq_complex_re, Complex.mul_re, hreal, zero_mul, sub_zero, H]
  have hpos : 0 < ∑ i, ‖P i v‖ ^ 2 := by
    refine lt_of_le_of_ne (sum_nonneg fun _ _ ↦ sq_nonneg _) fun hz ↦ ?_
    have hv0 : H v ≠ 0 := hv.apply_eq_smul.trans_ne (smul_ne_zero hzero hv.2)
    rw [← hz, mul_zero] at he
    exact (pow_pos (norm_pos_iff.mpr hv0) 2).ne' he
  have hx := h v
  change _ ≤ k * ‖H v‖ ^ 2 at hx
  rw [he, ← mul_assoc] at hx
  refine Or.inr (Complex.le_def.mpr ⟨?_, by simp [hreal]⟩)
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hx hpos) hk

/-- **Weighted finite-size criterion.** The regions `D b` can overlap in
any way. The rows of `w` may be signed, and several rows can test the
same region. For each term, the sum of local gains must cover its share of
the pairwise errors and `k` times the requested global gap. -/
theorem gap (P : ι → Module.End ℂ E) (hP : ∀ i, (P i).IsSymmetricProjection)
    (D : β → Finset ι) (w : β → ι → ℝ) (hw : ∀ b i, i ∉ D b → w b i = 0)
    (γ s : β → ℝ) (hγ : ∀ b, 0 ≤ γ b)
    (hg : ∀ b, ∀ μ : ℂ, Module.End.HasEigenvalue (∑ i ∈ D b, P i) μ →
      μ = 0 ∨ (γ b : ℂ) ≤ μ)
    {k : ℝ} (hk : 0 < k) (a : ι → ι → ℝ) (hs : ∀ i j, a i j = a j i)
    (ha : ∀ i j, (i = j ∧ coefficient w i j - k ≤ a i j) ∨
      (Commute (P i) (P j) ∧ coefficient w i j ≤ k ∧ 0 ≤ a i j) ∨
      |coefficient w i j - k| ≤ a i j)
    {δ : ℝ} (hδ : ∀ i, k * δ + (∑ j, a i j) ≤
      ∑ b, gain (D b) (γ b) (s b) (w b) i) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (∑ i, P i) μ → μ = 0 ∨ (δ : ℂ) ≤ μ := by
  refine spectral P hP hk fun v ↦ ?_
  have he := sum_le_sum (s := univ) fun i _ ↦
    mul_le_mul_of_nonneg_right (hδ i) (sq_nonneg ‖P i v‖)
  simp only [add_mul, sum_add_distrib, sum_mul] at he
  rw [← mul_sum, sum_comm (s := univ) (t := univ)
    (f := fun i b ↦ gain (D b) (γ b) (s b) (w b) i * ‖P i v‖ ^ 2)] at he
  have hlo := sum_le_sum (s := univ) fun b _ ↦ local_sq P hP _ _ (hw b) (hγ b) (hg b) (s b) v
  have hu := upper P hP w k a hs ha v
  simp only [sum_mul] at hu
  exact le_of_add_le_add_right (he.trans (hlo.trans hu))


omit [FiniteDimensional ℂ E] [Fintype ι] in
private lemma gain_bound (D : β → Finset ι) (w : β → ι → ℝ) (g : β → ℝ)
    {γ r S : ℝ} (hγ : 0 ≤ γ) (hr : 0 < r) (i : ι)
    (hS : S ≤ ∑ b, g b * w b i) (hS₀ : 0 ≤ S)
    (hr' : (∑ b with i ∈ D b, g b ^ 2) ≤ r) :
    γ * (S ^ 2 / r) ≤ ∑ b, gain (D b) γ (S / r * g b) (w b) i := by
  have he : ∑ b, gain (D b) γ (S / r * g b) (w b) i =
      γ * (2 * (S / r) * ∑ b, g b * w b i -
        (S / r) ^ 2 * ∑ b with i ∈ D b, g b ^ 2) := by
    simp only [gain, mul_pow, sum_filter, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    split <;> ring
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ hγ
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left hS (by positivity))
    (mul_le_mul_of_nonneg_left hr' (sq_nonneg _)))
  exact le_of_eq (by field_simp; ring)

/-- A uniform specialization. Usually `g` is one on the translated windows
of the main profile and zero on any extra squares. For each term at most
`m` noncommuting neighbours can have a mismatch, each of size at most `ε`. -/
theorem uniform_gap (P : ι → Module.End ℂ E) (hP : ∀ i, (P i).IsSymmetricProjection)
    (D : β → Finset ι) (w : β → ι → ℝ) (hw : ∀ b i, i ∉ D b → w b i = 0)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hg : ∀ b, ∀ μ : ℂ, Module.End.HasEigenvalue (∑ i ∈ D b, P i) μ →
      μ = 0 ∨ (γ : ℂ) ≤ μ)
    (g : β → ℝ) {r S : ℝ} (hr : 0 < r) (hS : 0 ≤ S)
    (hcov : ∀ i, (∑ b with i ∈ D b, g b ^ 2) ≤ r)
    (hmass : ∀ i, S ≤ ∑ b, g b * w b i)
    (N : ι → Finset ι) (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) {m : ℕ}
    (hm : ∀ i, (N i).card ≤ m)
    {k q ε : ℝ} (hk : 0 < k) (hε : 0 ≤ ε)
    (hq : ∀ i, coefficient w i i ≤ q)
    (hpair : ∀ i j, i ≠ j → (j ∈ N i ∧ |coefficient w i j - k| ≤ ε) ∨
      (Commute (P i) (P j) ∧ coefficient w i j ≤ k) ∨ coefficient w i j = k) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (∑ i, P i) μ →
      μ = 0 ∨ (((γ * (S ^ 2 / r) - (q - k + m * ε)) / k : ℝ) : ℂ) ≤ μ := by
  let a (i j : ι) := (if i = j then q - k else 0) + (if j ∈ N i then ε else 0)
  refine gap P hP D w hw (fun _ ↦ γ) (fun b ↦ S / r * g b) (fun _ ↦ hγ) hg hk a ?_ ?_ ?_
  · intro i j
    simp only [a, eq_comm (a := i) (b := j), hs i j]
  · intro i j
    have hz : 0 ≤ if j ∈ N i then ε else 0 := by split <;> simp [hε]
    by_cases hij : i = j
    · subst j
      refine Or.inl ⟨rfl, ?_⟩
      simp only [a]
      exact (sub_le_sub (hq i) (le_refl k)).trans (le_add_of_nonneg_right hz)
    right
    simp only [a, ite_eq_right hij, zero_add]
    rcases hpair i j hij with h | h | h
    · exact Or.inr (by simpa [h.1] using h.2)
    · exact Or.inl ⟨h.1, h.2, hz⟩
    · exact Or.inr (by rwa [h, sub_self, abs_zero])
  · intro i
    refine le_trans ?_ (gain_bound D w g hγ hr i (hmass i) hS (hcov i))
    have hc : ∑ j, a i j = q - k + (N i).card * ε := by
      simp [a, sum_add_distrib]
    rw [hc, mul_div_cancel₀ _ hk.ne']
    have hm' : ((N i).card : ℝ) ≤ m := by exact_mod_cast hm i
    linarith only [mul_le_mul_of_nonneg_right hm' hε]


/-- Dual test for an extremal threshold. Apply the quadratic estimate to
each weight channel separately. Only the *summed* incident and transverse
overlaps need to be ordered. In the square and cube certificates this
quadratic estimate is checked by integer Schur complements. -/
theorem dual_bound {X : Type*} (Q A B C M : X → ℝ) {t θ μ : ℝ}
    (hθ : -1 ≤ θ) (hμ : 0 ≤ μ)
    (hl : ∀ x, t * M x ≤ Q x - (1 - θ) * A x + μ * B x - (θ + μ) * C x)
    (w : β → X) (h₁ : ∑ b, A (w b) ≤ ∑ b, C (w b)) (h₂ : ∑ b, B (w b) ≤ ∑ b, C (w b))
    (hm : 0 < ∑ b, M (w b)) :
    t ≤ ((∑ b, Q (w b)) + (∑ b, C (w b)) - 2 * ∑ b, A (w b)) / ∑ b, M (w b) := by
  apply (le_div_iff₀ hm).mpr
  have h := sum_le_sum (s := univ) fun b _ ↦ hl (w b)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at h
  linarith only [h, mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + θ by linarith),
    mul_le_mul_of_nonneg_left h₂ hμ]

end TNLean.PEPS.BoxComparison
