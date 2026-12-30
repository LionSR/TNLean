/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicities of transfer modes on the boundary of a square

Consider diagonal eigenmatrices whose joint diagonal entries run through every tuple of
fourth roots of unity. A positive unital root acts on their span by a matrix contractive
for the sum of the absolute real and imaginary parts in each row. If the eigenvalue lies
in the interior of an edge of the square, every row has a single nonzero entry. Exactly
one factor in each product of length \(p\) has modulus less than one.

The multiplicity test concerns the channel roots in arXiv:1708.00029, Section 4.1.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of matrix product
  states: theory and applications*, arXiv:1708.00029, Section 4.1.
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace MPSTensor.Refinement

/-- The norm of a complex number as a vector of \(\ell^1_2(\mathbb R)\). -/
noncomputable def coordNorm (z : ℂ) : ℝ := |z.re| + |z.im|

theorem coordNorm_nonneg (z : ℂ) : 0 ≤ coordNorm z :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem coordNorm_mul_le (z w : ℂ) : coordNorm (z * w) ≤ coordNorm z * coordNorm w := by
  simp only [coordNorm, Complex.mul_re, Complex.mul_im]
  refine (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans_eq ?_
  simp only [abs_mul]
  ring

private theorem coordNorm_sum_le {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    coordNorm (∑ i, z i) ≤ ∑ i, coordNorm (z i) := by
  simp only [coordNorm, Complex.re_sum, Complex.im_sum, sum_add_distrib]
  exact add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)

/-- Squaring identifies the square with the region \(|z|+|\Im z|\le 1\). -/
theorem coordNorm_sq (z : ℂ) : coordNorm z ^ 2 = ‖z ^ 2‖ + |(z ^ 2).im| := by
  rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two z,
    Complex.mul_im, mul_comm z.im z.re, ← two_mul, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  unfold coordNorm
  nlinarith only [sq_abs z.re, sq_abs z.im]

private theorem mul_im_bound (z w : ℂ) :
    ‖z * w‖ + |(z * w).im| + |z.im| * |w.im| ≤ (‖z‖ + |z.im|) * (‖w‖ + |w.im|) := by
  rw [norm_mul, Complex.mul_im]
  have h := abs_add_le (z.re * w.im) (z.im * w.re)
  rw [abs_mul, abs_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (abs_nonneg w.im),
    mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm w) (abs_nonneg z.im)]

/-- If a product reaches the boundary \(|z|+|\Im z|=1\), at most one factor
has modulus below one. There is exactly one if the product has modulus below one. -/
theorem sum_nonunit_of_prod {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (h : ∀ i ∈ s, ‖z i‖ + |(z i).im| ≤ 1) :
    ‖∏ i ∈ s, z i‖ + |(∏ i ∈ s, z i).im| ≤ 1 ∧
    (‖∏ i ∈ s, z i‖ + |(∏ i ∈ s, z i).im| = 1 →
      ∑ i ∈ s, (if ‖z i‖ = 1 then 0 else 1 : ℕ) =
        if ‖∏ i ∈ s, z i‖ = 1 then 0 else 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hb, ih⟩ := ih fun j hj ↦ h j (mem_insert_of_mem hj)
    have ha := h i (mem_insert_self _ _)
    rw [prod_insert hi, sum_insert hi]
    let w := ∏ j ∈ s, z j
    have hm := mul_im_bound (z i) w
    have hl := mul_le_of_le_one_right (by positivity : 0 ≤ ‖z i‖ + |(z i).im|) hb
    have hr := mul_le_of_le_one_left (by positivity : 0 ≤ ‖w‖ + |w.im|) ha
    have hu := le_trans (le_add_of_nonneg_right
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))) hm
    refine ⟨hu.trans (hl.trans ha), fun he ↦ ?_⟩
    have hl' := ha.antisymm (he ▸ hu.trans hl)
    have hr' := hb.antisymm (he ▸ hu.trans hr)
    have hz : (z i).im = 0 ∨ w.im = 0 := by
      have hz' : |(z i).im| * |w.im| = 0 := by
        apply le_antisymm _ (by positivity)
        linarith only [hm.trans (hl.trans ha), he]
      simpa only [mul_eq_zero, abs_eq_zero] using hz'
    rw [ih hr', norm_mul]
    rcases hz with hz | hz
    · rw [hz, abs_zero, add_zero] at hl'
      simp [hl']
    · change w.im = 0 at hz
      change ‖w‖ + |w.im| = 1 at hr'
      rw [hz, abs_zero, add_zero] at hr'
      simp [← show w = ∏ j ∈ s, z j from rfl, hr']

/-- The four diagonal entries of a clock matrix, in cyclic order. -/
def clock : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

theorem coordNorm_clock (i : Fin 4) : coordNorm (clock i) = 1 := by
  fin_cases i <;> simp [coordNorm, clock]

theorem clock_injective : Function.Injective clock := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [clock, Complex.ext_iff] at h

theorem clock_add (i j : Fin 4) : clock (i + j) = clock i * clock j := by
  fin_cases i <;> fin_cases j <;> norm_num [clock]

private theorem rotate_to_edge (z : ℂ) :
    ∃ i : Fin 4, (z * clock i).re + (z * clock i).im = coordNorm z := by
  unfold coordNorm
  rcases le_total 0 z.re with hr | hr <;> rcases le_total 0 z.im with hi | hi
  · exact ⟨0, by simp [clock, abs_of_nonneg hr, abs_of_nonneg hi]⟩
  · exact ⟨1, by simp [clock, abs_of_nonneg hr, abs_of_nonpos hi, add_comm]⟩
  · exact ⟨3, by simp [clock, abs_of_nonpos hr, abs_of_nonneg hi, add_comm]⟩
  · exact ⟨2, by simp [clock, abs_of_nonpos hr, abs_of_nonpos hi]⟩

variable {n ι : Type*} [Finite n] [DecidableEq n]

section

variable [Fintype ι]

/-- A diagonal entry after a positive unital map is a convex combination of the
original diagonal entries. -/
theorem coordNorm_apply_le_one {F : Module.End ℂ (Matrix n n ℂ)}
    (hF : IsPositiveMap F) (h₁ : F 1 = 1) (f : n → Fin 4) (x : n) :
    coordNorm (F (diagonal (clock ∘ f)) x x) ≤ 1 := by
  let := Fintype.ofFinite n
  have h (y : n) : 0 ≤ F (single y y 1) x x := by
    refine (hF _ ?_).diag_nonneg
    rw [← diagonal_single, posSemidef_diagonal_iff]
    intro i
    by_cases hi : i = y <;> simp [hi]
  have hs : ∑ y, (F (single y y 1) x x).re = 1 := by
    rw [← Complex.re_sum, ← Matrix.sum_apply, ← map_sum, sum_single_one, h₁]
    simp
  rw [← sum_single_eq_diagonal, map_sum, Matrix.sum_apply]
  refine (coordNorm_sum_le _).trans (le_trans (sum_le_sum fun y _ ↦ ?_) hs.le)
  rw [show single y y ((clock ∘ f) y) = clock (f y) • single y y (1 : ℂ) by
    rw [smul_single, smul_eq_mul, mul_one]; rfl, map_smul, Matrix.smul_apply, smul_eq_mul]
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp (h y)
  refine (coordNorm_mul_le _ _).trans_eq ?_
  rw [coordNorm_clock, one_mul, coordNorm, ← hi, abs_zero, add_zero, abs_of_nonneg hr]

private theorem row_bound {F : Module.End ℂ (Matrix n n ℂ)}
    (hF : IsPositiveMap F) (h₁ : F 1 = 1) (f : n → Fin 4)
    {v : ι → n → Fin 4} (hv : ∀ a : ι → Fin 4, ∃ x, ∀ i, v i x = a i)
    {c : ι → ℂ} (hc : ∑ i, c i • diagonal (clock ∘ v i) = F (diagonal (clock ∘ f))) :
    ∑ i, coordNorm (c i) ≤ 1 := by
  choose a ha using fun i ↦ rotate_to_edge (c i)
  obtain ⟨x, hx⟩ := hv a
  have h := coordNorm_apply_le_one hF h₁ f x
  rw [← hc, Matrix.sum_apply] at h
  simp only [Matrix.smul_apply, diagonal_apply_eq, Function.comp_apply, smul_eq_mul, hx] at h
  simp_rw [← ha]
  rw [sum_add_distrib, ← Complex.re_sum, ← Complex.im_sum]
  exact (add_le_add (le_abs_self _) (le_abs_self _)).trans h

omit [Finite n] in
private theorem coeff_eq {v : ι → n → Fin 4}
    (hv : ∀ a : ι → Fin 4, ∃ x, ∀ i, v i x = a i)
    {c : ι → ℂ} {z : ℂ} {i : ι}
    (h : ∑ j, c j • diagonal (clock ∘ v j) = z • diagonal (clock ∘ v i)) : c i = z := by
  classical
  obtain ⟨x, hx⟩ := hv fun _ ↦ 0
  obtain ⟨y, hy⟩ := hv fun j ↦ if j = i then 2 else 0
  have he := congrArg (fun M ↦ M x x - M y y) h
  simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply_eq, Function.comp_apply,
    smul_eq_mul, ← sum_sub_distrib, hx, hy] at he
  rw [sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ (h (mem_univ _)).elim),
    ite_eq_left rfl] at he
  simp [clock] at he
  linear_combination (norm := ring) he / 2

private theorem exists_full_entry {a b : ι → ℂ}
    (ha : ∀ i, coordNorm (a i) ≤ 1) (hb : ∑ i, coordNorm (b i) ≤ 1)
    (h : coordNorm (∑ i, b i * a i) = 1) :
    ∃ i, coordNorm (a i) = 1 := by
  have h₁ : 1 ≤ ∑ i, coordNorm (b i) * coordNorm (a i) := by
    rw [← h]
    exact (coordNorm_sum_le _).trans (sum_le_sum fun i _ ↦ coordNorm_mul_le _ _)
  have hle (i : ι) (_ : i ∈ univ) :
      coordNorm (b i) * coordNorm (a i) ≤ coordNorm (b i) :=
    mul_le_of_le_one_right (coordNorm_nonneg _) (ha i)
  have he := (sum_eq_sum_iff_of_le hle).mp ((sum_le_sum hle).antisymm (hb.trans h₁))
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero <|
    ne_of_gt (lt_of_lt_of_le zero_lt_one (h₁.trans (sum_le_sum hle)))
  exact ⟨i, mul_left_cancel₀ hne ((he i hi).trans (mul_one _).symm)⟩

private theorem off_entry_eq_zero {a : ι → ℂ} {i j : ι}
    (ha : ∑ k, coordNorm (a k) ≤ 1) (hi : coordNorm (a i) = 1) (hj : j ≠ i) : a j = 0 := by
  classical
  rw [← sum_erase_add _ _ (mem_univ i), hi, add_le_iff_nonpos_left] at ha
  have h := (single_le_sum (s := univ.erase i) (f := fun k ↦ coordNorm (a k))
    (fun _ _ ↦ coordNorm_nonneg _) (mem_erase.mpr ⟨hj, mem_univ _⟩)).trans ha
  exact norm_le_zero_iff.mp ((Complex.norm_le_abs_re_add_abs_im _).trans h)

end

/-- Each commuting positive unital factor acts by a weighted permutation
on the independent clocks. The weights lie on the boundary of the square,
and the permutation preserves the eigenvalue of each clock. -/
theorem exists_perm_of_clock_modes [Finite ι] {E F G : Module.End ℂ (Matrix n n ℂ)}
    (hF : IsPositiveMap F) (h₁ : F 1 = 1) (hG : IsPositiveMap G) (h₂ : G 1 = 1)
    (hfg : F * G = E) (hgf : G * F = E)
    {v : ι → n → Fin 4} (hv : ∀ a : ι → Fin 4, ∃ x, ∀ i, v i x = a i)
    (Z : ι → Matrix n n ℂ) (hZ : ∀ i, Z i = diagonal (clock ∘ v i))
    {z : ι → ℂ} (hz : ∀ i, coordNorm (z i) = 1) (hpow : ∀ i, E (Z i) = z i • Z i)
    (hspan : ∀ i X, E X = z i • X → X ∈ Submodule.span ℂ (Set.range Z)) :
    ∃ (σ : Equiv.Perm ι) (a : ι → ℂ), (∀ i, coordNorm (a i) = 1) ∧
      (∀ i, F (Z i) = a i • Z (σ i)) ∧ ∀ i, z (σ i) = z i := by
  classical
  let := Fintype.ofFinite ι
  have hef : E * F = F * E := by rw [← hfg, mul_assoc, hgf, hfg]
  have heg : E * G = G * E := by rw [← hgf, mul_assoc, hfg, hgf]
  have rows {L : Module.End ℂ (Matrix n n ℂ)}
      (hl : IsPositiveMap L) (hl₁ : L 1 = 1) (hc : E * L = L * E) (i : ι) :
      ∃ c : ι → ℂ, (∑ j, c j • Z j) = L (Z i) ∧ ∑ j, coordNorm (c j) ≤ 1 := by
    have hcomm : E (L (Z i)) = z i • L (Z i) := by
      rw [← mul_apply_eq_comp, hc, mul_apply_eq_comp, hpow, map_smul]
    obtain ⟨c, h⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hspan i _ hcomm)
    exact ⟨c, h, row_bound hl hl₁ (v i) hv (by simpa only [hZ] using h)⟩
  choose A hA ha using rows hF h₁ hef
  have full (i : ι) : ∃ j, coordNorm (A j i) = 1 := by
    obtain ⟨b, hb, hb'⟩ := rows hG h₂ heg i
    have he : ∑ j, (∑ k, b k * A k j) • Z j = z i • Z i := by
      simp_rw [sum_smul, mul_smul]
      rw [sum_comm]
      simp_rw [← Finset.smul_sum, hA, ← map_smul, ← map_sum, hb,
        ← mul_apply_eq_comp, hfg, hpow]
    have hc : ∑ k, b k * A k i = z i :=
      coeff_eq hv (by simpa only [hZ] using he)
    refine exists_full_entry (a := fun j ↦ A j i) (fun j ↦ ?_) hb' (hc ▸ hz i)
    exact (single_le_sum (fun k _ ↦ coordNorm_nonneg (A j k)) (mem_univ i)).trans (ha j)
  choose f hf using full
  have hf' : Function.Injective f := by
    intro i j hij
    by_contra hne
    have he := off_entry_eq_zero (ha (f j)) (hf j) hne
    rw [← hij] at he
    have hh := hf i
    simp [he, coordNorm] at hh
  let σ := (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf')).symm
  have hs (i : ι) : coordNorm (A i (σ i)) = 1 := by
    simpa only [show f (σ i) = i from σ.symm_apply_apply i] using hf (σ i)
  let a (i : ι) := A i (σ i)
  have he (i : ι) : F (Z i) = a i • Z (σ i) := by
    rw [← hA, sum_eq_single (σ i)]
    · intro j _ hj
      rw [off_entry_eq_zero (ha i) (hs i) hj, zero_smul]
    · simp
  obtain ⟨x, hx⟩ := hv fun _ ↦ 0
  refine ⟨σ, a, hs, he, fun i ↦ ?_⟩
  have ha' : a i ≠ 0 := fun e ↦ by simpa [e, coordNorm] using (show
    coordNorm (a i) = 1 from hs i)
  have h : E (F (Z i)) = F (E (Z i)) := LinearMap.congr_fun hef (Z i)
  rw [hpow, map_smul, he, map_smul, hpow, smul_smul, smul_smul] at h
  apply mul_left_cancel₀ ha'
  rw [mul_comm (a i) (z i)]
  simpa only [Matrix.smul_apply, hZ, diagonal_apply_eq, Function.comp_apply, hx,
    show clock 0 = 1 from rfl, smul_eq_mul, mul_one] using congrArg (fun X ↦ X x x) h

/-- Each group of clock coordinates with the same eigenvalue has exactly one
non-unit weight per \(p\) coordinates. Testing against a function of the eigenvalue
permits simultaneous counting of the whole set and each individual group. -/
theorem count_of_clock_modes [Fintype ι] {F : Module.End ℂ (Matrix n n ℂ)}
    (hF : IsPositiveMap F) (h₁ : F 1 = 1) {p : ℕ} (hp : 0 < p)
    {v : ι → n → Fin 4} (hv : ∀ a : ι → Fin 4, ∃ x, ∀ i, v i x = a i)
    (Z : ι → Matrix n n ℂ) (hZ : ∀ i, Z i = diagonal (clock ∘ v i))
    {z : ι → ℂ} (hz : ∀ i, coordNorm (z i) = 1) (hn : ∀ i, ‖z i ^ 2‖ ≠ 1)
    (hpow : ∀ i, (F ^ p) (Z i) = z i • Z i)
    (hspan : ∀ i X, (F ^ p) X = z i • X → X ∈ Submodule.span ℂ (Set.range Z)) :
    ∃ (σ : Equiv.Perm ι) (a : ι → ℂ), (∀ i, coordNorm (a i) = 1) ∧
      (∀ i, F (Z i) = a i • Z (σ i)) ∧ (∀ i, z (σ i) = z i) ∧
      σ ^ p = 1 ∧
      (∀ i, ∑ r ∈ range p, (if ‖a ((σ ^ r) i) ^ 2‖ = 1 then 0 else 1 : ℕ) = 1) ∧
      ∀ g : ℂ → ℕ, ∑ i, g (z i) = p * ∑ i, g (z i) * (if ‖a i ^ 2‖ = 1 then 0 else 1) := by
  have h₂ : (F ^ (p - 1)) 1 = 1 := by
    rw [pow_apply_eq_iterate]
    exact Function.iterate_fixed h₁ _
  obtain ⟨σ, a, ha, he, hzσ⟩ := exists_perm_of_clock_modes hF h₁ (hF.pow _) h₂
    (E := F ^ p) (by rw [← pow_succ', Nat.sub_add_cancel hp])
    (by rw [← pow_succ, Nat.sub_add_cancel hp]) hv Z hZ hz hpow hspan
  have hit (i : ι) (m : ℕ) :
      (F ^ m) (Z i) = (∏ r ∈ range m, a ((σ ^ r) i)) • Z ((σ ^ m) i) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he, smul_smul, prod_range_succ,
        pow_succ', Equiv.Perm.mul_apply]
  obtain ⟨x, hx⟩ := hv fun _ ↦ 0
  have hpz (i : ι) : ∏ r ∈ range p, a ((σ ^ r) i) = z i := by
    have h := congrArg (fun X ↦ X x x) ((hit i p).symm.trans (hpow i))
    simpa only [Matrix.smul_apply, hZ, diagonal_apply_eq, Function.comp_apply, hx,
      show clock 0 = 1 from rfl, smul_eq_mul, mul_one] using h
  have hzpow (i : ι) (m : ℕ) : z ((σ ^ m) i) = z i := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hzσ, ih]
  let b (i : ι) : ℕ := if ‖a i ^ 2‖ = 1 then 0 else 1
  have hsum (i : ι) : ∑ r ∈ range p, b ((σ ^ r) i) = 1 := by
    have h := (sum_nonunit_of_prod (range p) (fun r ↦ a ((σ ^ r) i) ^ 2) (by
      intro r _
      rw [← coordNorm_sq, ha, one_pow])).2
    rw [prod_pow, hpz, ← coordNorm_sq, hz, one_pow, ite_eq_right (hn i)] at h
    exact h rfl
  have hcycle : σ ^ p = 1 := by
    classical
    ext i
    change (σ ^ p) i = i
    by_contra hn
    have h := (hit i p).symm.trans (hpow i)
    rw [hpz] at h
    have hne : z i ≠ 0 := fun he ↦ by simpa [he, coordNorm] using hz i
    have hZeq := smul_right_injective _ hne h
    obtain ⟨y, hy⟩ := hv fun j ↦ if j = i then 2 else 0
    have heq := congrArg (fun X ↦ X y y) hZeq
    norm_num [hZ, hy, hn, clock] at heq
  refine ⟨σ, a, ha, he, hzσ, hcycle, hsum, fun g ↦ ?_⟩
  calc
    ∑ i, g (z i) = ∑ i, ∑ r ∈ range p, g (z ((σ ^ r) i)) * b ((σ ^ r) i) := by
      simp_rw [hzpow, ← Finset.mul_sum, hsum, mul_one]
    _ = ∑ _r ∈ range p, ∑ i, g (z i) * b i := by
      rw [sum_comm]
      exact sum_congr rfl fun r _ ↦ Equiv.sum_comp (σ ^ r) fun i ↦ g (z i) * b i
    _ = p * ∑ i, g (z i) * b i := by simp

end MPSTensor.Refinement
