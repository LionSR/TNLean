/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import QICLean.ManyBody.Hamiltonian.KernelGap
public import QICLean.Algebra.Kronecker.PiKroneckerProducts

/-!
# A spectral gap from lower bounds on anticommutators

Let `H = ∑ᵢ hᵢ` with positive terms `hᵢ ≤ hᵢ²`. Lower bounds
`hᵢ hⱼ + hⱼ hᵢ ≥ -cᵢⱼ (hᵢ + hⱼ)` with small row sums of `c` give `H² ≥ Δ H`, hence a gap above
the kernel. Such a bound survives a deformation `h ↦ (⨂ T v) h (⨂ T v)` with every `T v` close
to the identity, with a constant that depends only on the number of common sites and of the
remaining sites of the two terms.

Source: arXiv:1010.3732, Section III, eqs. `eq:comm-lowerbnd-for-gap`, `eq:comm-gap-simple`
(lines 1412–1437), and Appendix "Robustness of the 2D gap" (lines 2920–3017).

## Main statements

* `TNLean.PEPS.smul_sum_le_sum_mul_sum`: `Δ H ≤ H²` from the anticommutator bounds.
* `TNLean.PEPS.eq_zero_or_le_of_hasEigenvalue_of_smul_le_mul_self`: `Δ H ≤ H²` gives the gap.
* `TNLean.PEPS.anticommutator_deform_nonneg`: robustness of the bound for two projections.
* `TNLean.PEPS.anticommutator_place_deform_nonneg`: the same for terms on two regions.
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Matrix

namespace TNLean.PEPS

section Criterion

variable {n ι : Type*} [Fintype n] [Fintype ι] [DecidableEq ι]

/-- **The square of a sum of positive terms.** If `hᵢ ≤ hᵢ²`, if
`hᵢ hⱼ + hⱼ hᵢ ≥ -cᵢⱼ (hᵢ + hⱼ)` for `i ≠ j` with `c` symmetric, and if every row sum of `c` off
the diagonal is at most `1 - Δ`, then `Δ H ≤ H²` for `H = ∑ᵢ hᵢ`.
Source: arXiv:1010.3732, eq. `eq:comm-gap-simple`, lines 1424–1433. -/
theorem smul_sum_le_sum_mul_sum {h : ι → Matrix n n ℂ} (h0 : ∀ i, 0 ≤ h i)
    (hsq : ∀ i, h i ≤ h i * h i) {c : ι → ι → ℝ} (hc : ∀ i j, c i j = c j i)
    (hpair : ∀ i j, i ≠ j → 0 ≤ h i * h j + h j * h i + c i j • (h i + h j))
    {Δ : ℝ} (hrow : ∀ i, ∑ j with j ≠ i, c i j ≤ 1 - Δ) :
    Δ • ∑ i, h i ≤ (∑ i, h i) * ∑ i, h i := by
  have hoff : 0 ≤ ∑ i, ∑ j with j ≠ i, (h i * h j + h j * h i + c i j • (h i + h j)) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦
      hpair i j (Finset.mem_filter.mp hj).2.symm
  have hswap (f : ι → ι → Matrix n n ℂ) :
      ∑ i, ∑ j with j ≠ i, f j i = ∑ i, ∑ j with j ≠ i, f i j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp only [ne_comm]
  have hsplit : ∑ i, ∑ j with j ≠ i, (h i * h j + h j * h i + c i j • (h i + h j)) =
      (2 : ℝ) • (∑ i, ∑ j with j ≠ i, h i * h j + ∑ i, (∑ j with j ≠ i, c i j) • h i) := by
    simp only [Finset.sum_add_distrib, smul_add]
    rw [hswap fun i j ↦ h i * h j]
    have h2 : ∑ i, ∑ j with j ≠ i, c i j • h j = ∑ i, ∑ j with j ≠ i, c i j • h i := by
      rw [← hswap fun i j ↦ c i j • h i]
      simp only [hc]
    rw [h2]
    simp only [Finset.sum_smul, two_smul]
  have hsquare : (∑ i, h i) * ∑ i, h i =
      ∑ i, h i * h i + ∑ i, ∑ j with j ≠ i, h i * h j := by
    rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.filter_ne', Finset.add_sum_erase _ (fun j ↦ h i * h j) (Finset.mem_univ i)]
  have hrow' : ∑ i, (∑ j with j ≠ i, c i j) • h i ≤ ∑ i, (1 - Δ) • h i :=
    Finset.sum_le_sum fun i _ ↦ smul_le_smul_of_nonneg_right (hrow i) (h0 i)
  have hdiag : ∑ i, h i ≤ ∑ i, h i * h i := Finset.sum_le_sum fun i _ ↦ hsq i
  rw [hsplit] at hoff
  have hoff' : 0 ≤ ∑ i, ∑ j with j ≠ i, h i * h j + ∑ i, (∑ j with j ≠ i, c i j) • h i := by
    have := smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hoff
    rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this
  rw [hsquare, ← sub_nonneg]
  have := add_nonneg (add_nonneg hoff' (sub_nonneg.mpr hrow')) (sub_nonneg.mpr hdiag)
  refine this.trans_eq ?_
  simp only [sub_smul, one_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
  abel

private theorem nonneg_of_mul_nonneg {z w : ℂ} (hw : 0 < w) (h : 0 ≤ z * w) : 0 ≤ z := by
  rw [Complex.lt_def] at hw
  rw [Complex.le_def] at h ⊢
  have him : w.im = 0 := hw.2.symm
  simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im, him, mul_zero,
    sub_zero, zero_add] at hw h ⊢
  exact ⟨nonneg_of_mul_nonneg_left h.1 hw.1,
    ((mul_eq_zero.mp h.2.symm).resolve_right hw.1.ne').symm⟩

/-- **From `Δ H ≤ H²` to the gap.** Every eigenvalue of a positive matrix `H` with `Δ H ≤ H²` is
`0` or at least `Δ`. Source: arXiv:1010.3732, lines 1434–1437. -/
theorem eq_zero_or_le_of_hasEigenvalue_of_smul_le_mul_self [DecidableEq n]
    {H : Matrix n n ℂ} (hH : 0 ≤ H) {Δ : ℝ} (h : Δ • H ≤ H * H) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (toEuclideanLin H) μ) : μ = 0 ∨ (Δ : ℂ) ≤ μ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv0 : WithLp.ofLp v ≠ 0 := fun h0 ↦ hv.2 (by ext i; simpa using congrFun h0 i)
  have hHv : H *ᵥ WithLp.ofLp v = μ • WithLp.ofLp v :=
    congrArg WithLp.ofLp hv.apply_eq_smul
  have hN : 0 < star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp v :=
    dotProduct_star_self_pos_iff.mpr hv0
  have h1 := (Matrix.nonneg_iff_posSemidef.mp hH).dotProduct_mulVec_nonneg (WithLp.ofLp v)
  have h2 := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg (WithLp.ofLp v)
  rw [hHv, dotProduct_smul, smul_eq_mul] at h1
  have hμ0 : 0 ≤ μ := nonneg_of_mul_nonneg hN h1
  rw [sub_mulVec, ← mulVec_mulVec, smul_mulVec, hHv, mulVec_smul, hHv, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul] at h2
  have h3 : 0 ≤ (μ * (μ - Δ)) * (star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp v) := by
    refine h2.trans_eq ?_
    simp only [smul_eq_mul, Complex.real_smul]
    ring
  have h4 : 0 ≤ μ * (μ - Δ) := nonneg_of_mul_nonneg hN h3
  by_cases hz : μ = 0
  · exact Or.inl hz
  · refine Or.inr (sub_nonneg.mp (nonneg_of_mul_nonneg (lt_of_le_of_ne hμ0 (Ne.symm hz)) ?_))
    rwa [mul_comm]

end Criterion

section Deformation

variable {n : Type*} [Fintype n]

private theorem mul_mul_self_le {h C : Matrix n n ℂ} [DecidableEq n] (hh : h.IsHermitian)
    (hP : h * h = h) {α : ℝ} (hC : C ≤ α • 1) : h * C * h ≤ α • h := by
  have := star_left_conjugate_le_conjugate hC h
  simpa [star_eq_conjTranspose, hh.eq, hP] using this

/-- **Robustness of the anticommutator bound.** Let `h` and `k` be projections with
`h k + k h ≥ -c (h + k)`, `c ≥ 0`. Let `A`, `B`, `C` be commuting Hermitian matrices, `A` commuting
with `k` and `C` with `h`, such that `1 ≤ B² ≤ β` and `A², C² ≤ α`. Then the deformed terms
`h' = A B h A B` and `k' = B C k B C` satisfy `h' k' + k' h' ≥ -α γ (h' + k')` with
`γ = ((β + 1) c + β - 1) / 2`. For `c ≤ 1` this improves the constant `γ = c + β - 1` of
arXiv:1010.3732, lines 2986–3017. -/
theorem anticommutator_deform_nonneg [DecidableEq n] {h k A B C : Matrix n n ℂ}
    (hh : h.IsHermitian) (hhP : h * h = h) (hk : k.IsHermitian) (hkP : k * k = k)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian)
    (hAB : Commute A B) (hAC : Commute A C) (hBC : Commute B C)
    (hAk : Commute A k) (hCh : Commute C h) {α β c : ℝ}
    (hc : 0 ≤ c) (hβ : 1 ≤ β) (hB1 : 1 ≤ B * B) (hBβ : B * B ≤ β • 1)
    (hAα : A * A ≤ α • 1) (hCα : C * C ≤ α • 1)
    (hpair : 0 ≤ h * k + k * h + c • (h + k)) :
    0 ≤ (A * B * h * (A * B)) * (B * C * k * (B * C)) +
        (B * C * k * (B * C)) * (A * B * h * (A * B)) +
      (α * (((β + 1) * c + β - 1) / 2)) • (A * B * h * (A * B) + B * C * k * (B * C)) := by
  set S := A * B * C with hS
  have hSH : Sᴴ = S := by
    rw [hS, conjTranspose_mul, conjTranspose_mul, hA.eq, hB.eq, hC.eq, ← mul_assoc,
      ← hBC.eq, mul_assoc, ← hAC.eq, ← mul_assoc, ← hAB.eq]
  have hSAB : S = C * (A * B) := by rw [hS]; exact ((hAC.mul_left hBC).eq)
  have hSBC : S = A * (B * C) := by rw [hS, mul_assoc]
  have hSBC' : S = B * C * A := by rw [hSBC]; exact ((hAB.mul_right hAC).eq)
  -- The two products are conjugates by `S`.
  have hprod : (A * B * h * (A * B)) * (B * C * k * (B * C)) = S * (h * (B * B) * k) * S := by
    calc _ = A * B * h * A * (B * B) * (C * k) * (B * C) := by simp only [mul_assoc]
      _ = _ := ?_
    have e1 : S * (h * (B * B) * k) * S = (A * B) * (C * h) * (B * B) * (k * A) * (B * C) := by
      conv_lhs => rw [show S * (h * (B * B) * k) * S = S * (h * (B * B) * k) * (A * (B * C)) by
        rw [← hSBC]]
      rw [hS]; simp only [mul_assoc]
    rw [e1, hCh.eq, ← hAk.eq]
    have e2 : A * (B * B) * C = C * (B * B) * A := by
      rw [(hAB.mul_right hAB).eq, mul_assoc, hAC.eq, ← mul_assoc, (hBC.mul_left hBC).eq]
    calc _ = A * B * h * (A * (B * B) * C) * k * (B * C) := by simp only [mul_assoc]
      _ = _ := by rw [e2]; simp only [mul_assoc]
  have hprod' : (B * C * k * (B * C)) * (A * B * h * (A * B)) = S * (k * (B * B) * h) * S := by
    have := congrArg conjTranspose hprod
    simp only [conjTranspose_mul, hSH, hh.eq, hk.eq, hA.eq, hB.eq, hC.eq] at this
    rw [← hAB.eq, ← hBC.eq] at this
    simpa only [mul_assoc] using this
  -- The two terms dominate the conjugates by `S`.
  have hα : 0 ≤ α • h - h * (C * C) * h := sub_nonneg.mpr (mul_mul_self_le hh hhP hCα)
  have hα' : 0 ≤ α • k - k * (A * A) * k := sub_nonneg.mpr (mul_mul_self_le hk hkP hAα)
  have hABH : (A * B)ᴴ = A * B := by rw [conjTranspose_mul, hA.eq, hB.eq, hAB.eq]
  have hBCH : (B * C)ᴴ = B * C := by rw [conjTranspose_mul, hB.eq, hC.eq, hBC.eq]
  have hterm : 0 ≤ α • (A * B * h * (A * B)) - S * h * S := by
    have := star_left_conjugate_nonneg hα (A * B)
    rw [star_eq_conjTranspose, hABH] at this
    refine this.trans_eq ?_
    have e : h * (C * C) * h = C * h * C := by
      rw [← (hCh.mul_left hCh).eq, mul_assoc, hhP, mul_assoc, mul_assoc, hCh.eq]
    have e' : S * h * S = A * B * (C * h * C) * (A * B) := by
      conv_lhs => rw [show S * h * S = A * B * C * h * (C * (A * B)) by rw [← hSAB]]
      simp only [mul_assoc]
    rw [e', e, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  have hterm' : 0 ≤ α • (B * C * k * (B * C)) - S * k * S := by
    have := star_left_conjugate_nonneg hα' (B * C)
    rw [star_eq_conjTranspose, hBCH] at this
    refine this.trans_eq ?_
    have e : k * (A * A) * k = A * k * A := by
      rw [← (hAk.mul_left hAk).eq, mul_assoc, hkP, mul_assoc, mul_assoc, hAk.eq]
    have e' : S * k * S = B * C * (A * k * A) * (B * C) := by
      conv_lhs => rw [show S * k * S = B * C * A * k * (A * (B * C)) by rw [← hSBC, ← hSBC']]
      simp only [mul_assoc]
    rw [e', e, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  -- The estimate without the outer factors.
  have hΘ : 0 ≤ (h + k) * (B * B - 1) * (h + k) := by
    have := star_left_conjugate_nonneg (sub_nonneg.mpr hB1) (h + k)
    rwa [star_eq_conjTranspose, conjTranspose_add, hh.eq, hk.eq] at this
  have hΞ : 0 ≤ (h - k) * (β • 1 - B * B) * (h - k) := by
    have := star_left_conjugate_nonneg (sub_nonneg.mpr hBβ) (h - k)
    rwa [star_eq_conjTranspose, conjTranspose_sub, hh.eq, hk.eq] at this
  have hcore : 0 ≤ h * (B * B) * k + k * (B * B) * h + (((β + 1) * c + β - 1) / 2) • (h + k) := by
    refine (add_nonneg (smul_nonneg (by linarith : 0 ≤ (β + 1) / 2) hpair)
      (smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (add_nonneg hΘ hΞ))).trans_eq ?_
    simp only [mul_sub, sub_mul, add_mul, mul_add, mul_one, mul_smul_comm, smul_mul_assoc, hhP, hkP]
    module
  have hS0 := star_left_conjugate_nonneg hcore S
  rw [star_eq_conjTranspose, hSH] at hS0
  have hγ : 0 ≤ ((β + 1) * c + β - 1) / 2 := by
    linarith [mul_nonneg (zero_le_one.trans hβ) hc]
  refine (add_nonneg hS0 (smul_nonneg hγ (add_nonneg hterm hterm'))).trans_eq ?_
  rw [hprod, hprod']
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub, smul_smul,
    mul_comm α]
  abel

end Deformation

section Sites

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

/-- The product operator with the matrix `T v` at the sites `v` of `s` and the identity
elsewhere. -/
def productOn (T : V → Matrix α α ℂ) (s : Finset V) : Matrix (V → α) (V → α) ℂ :=
  piKronecker fun v ↦ if v ∈ s then T v else 1

omit [Fintype α] in
theorem isHermitian_productOn {T : V → Matrix α α ℂ} (hT : ∀ v, (T v).IsHermitian) (s : Finset V) :
    (productOn T s).IsHermitian :=
  IsHermitian.piKronecker fun v ↦ by
    by_cases hv : v ∈ s <;> simp [hv, hT, isHermitian_one]

theorem productOn_mul_productOn_of_disjoint (T : V → Matrix α α ℂ) {s t : Finset V}
    (hst : Disjoint s t) : productOn T s * productOn T t = productOn T (s ∪ t) := by
  rw [productOn, productOn, productOn, piKronecker_mul]
  congr 1
  funext v
  by_cases hs : v ∈ s
  · simp [hs, Finset.disjoint_left.mp hst hs]
  · simp [hs]

theorem commute_productOn (T : V → Matrix α α ℂ) (s t : Finset V) :
    Commute (productOn T s) (productOn T t) := by
  rw [Commute, SemiconjBy, productOn, productOn, piKronecker_mul, piKronecker_mul]
  congr 1
  funext v
  by_cases hs : v ∈ s <;> by_cases ht : v ∈ t <;> simp [hs, ht]

theorem productOn_mem_supportedOperators (T : V → Matrix α α ℂ) (s : Finset V) :
    productOn T s ∈ ManyBody.supportedOperators (fun _ : V ↦ α) s :=
  ManyBody.piKronecker_mem_supportedOperators fun v hv ↦ by simp [hv]

/-- If `1 ≤ (T v)² ≤ μ` for all `v`, the square of the product of the `T v` over `s` lies between
`1` and `μ ^ |s|`. -/
theorem one_le_productOn_mul_self {T : V → Matrix α α ℂ} (hT : ∀ v, (T v).IsHermitian) {μ : ℝ}
    (hμ : 0 ≤ μ) (h1 : ∀ v, 1 ≤ T v * T v) (h2 : ∀ v, T v * T v ≤ μ • 1) (s : Finset V) :
    1 ≤ productOn T s * productOn T s ∧
      productOn T s * productOn T s ≤ μ ^ s.card • (1 : Matrix (V → α) (V → α) ℂ) := by
  induction s using Finset.induction_on with
  | empty =>
    have : productOn T (∅ : Finset V) = 1 := by simp [productOn]
    simp [this]
  | insert v s hv ih =>
    have hsingle : productOn T {v} * productOn T {v} =
        ManyBody.placeAt (X := fun _ : V ↦ α) v (T v * T v) := by
      rw [ManyBody.placeAt_eq_piKronecker, productOn, piKronecker_mul]
      congr 1
      funext u
      by_cases hu : u = v
      · subst hu; simp
      · simp [hu]
    have hl : 1 ≤ productOn T {v} * productOn T {v} := by
      rw [hsingle, ← ManyBody.placeAt_one (X := fun _ : V ↦ α) v]
      exact ManyBody.placeAt_le_placeAt (h1 v)
    have hu : productOn T {v} * productOn T {v} ≤ μ • (1 : Matrix (V → α) (V → α) ℂ) := by
      have := ManyBody.placeAt_le_placeAt (X := fun _ : V ↦ α) (v := v) (h2 v)
      rwa [← hsingle, ← Complex.coe_smul, ManyBody.placeAt_smul, ManyBody.placeAt_one,
        Complex.coe_smul] at this
    have hins : productOn T (insert v s) = productOn T {v} * productOn T s := by
      rw [productOn_mul_productOn_of_disjoint T (Finset.disjoint_singleton_left.mpr hv),
        Finset.insert_eq]
    have hsq : productOn T (insert v s) * productOn T (insert v s) =
        star (productOn T s) * (productOn T {v} * productOn T {v}) * productOn T s := by
      rw [star_eq_conjTranspose, (isHermitian_productOn hT s).eq, hins]
      nth_rewrite 1 [(commute_productOn T {v} s).eq]
      simp only [mul_assoc]
    have hstar : star (productOn T s) * productOn T s = productOn T s * productOn T s := by
      rw [star_eq_conjTranspose, (isHermitian_productOn hT s).eq]
    rw [hsq]
    constructor
    · have := star_left_conjugate_le_conjugate hl (productOn T s)
      rw [mul_one, hstar] at this
      exact ih.1.trans this
    · have := star_left_conjugate_le_conjugate hu (productOn T s)
      rw [mul_smul_comm, mul_one, smul_mul_assoc, hstar] at this
      refine this.trans ((smul_le_smul_of_nonneg_left ih.2 hμ).trans_eq ?_)
      rw [smul_smul, Finset.card_insert_of_notMem hv, pow_succ']

/-- The local term `(⨂ T v) K (⨂ T v)` on the region `D`, with the matrix `T v` at the site `v`.
Source: arXiv:1010.3732, lines 2963–2971. -/
def conjProduct (T : V → Matrix α α ℂ) (D : Finset V)
    (K : Matrix (ManyBody.RegionConfig (fun _ : V ↦ α) D)
      (ManyBody.RegionConfig (fun _ : V ↦ α) D) ℂ) :
    Matrix (ManyBody.RegionConfig (fun _ : V ↦ α) D)
      (ManyBody.RegionConfig (fun _ : V ↦ α) D) ℂ :=
  piKronecker (fun v : {v // v ∈ D} ↦ T v) * K * piKronecker (fun v : {v // v ∈ D} ↦ T v)

omit [Fintype V] [DecidableEq α] in
theorem conjProduct_nonneg {T : V → Matrix α α ℂ} (hT : ∀ v, (T v).IsHermitian) {D : Finset V}
    {K : Matrix (ManyBody.RegionConfig (fun _ : V ↦ α) D)
      (ManyBody.RegionConfig (fun _ : V ↦ α) D) ℂ} (hK : 0 ≤ K) : 0 ≤ conjProduct T D K := by
  have := star_left_conjugate_nonneg hK (piKronecker fun v : {v // v ∈ D} ↦ T v)
  rwa [star_eq_conjTranspose, (IsHermitian.piKronecker fun v : {v // v ∈ D} ↦ hT v).eq] at this

omit [Fintype V] in
/-- The deformation of a projection by matrices with `1 ≤ (T v)²` is at most its square.
Source: arXiv:1010.3732, lines 2935–2943, where `h̃ᵢ² ≥ h̃ᵢ` is used for the deformed terms. -/
theorem conjProduct_le_mul_self {T : V → Matrix α α ℂ} (hT : ∀ v, (T v).IsHermitian) {μ : ℝ}
    (hμ : 0 ≤ μ) (h1 : ∀ v, 1 ≤ T v * T v) (h2 : ∀ v, T v * T v ≤ μ • 1) {D : Finset V}
    {K : Matrix (ManyBody.RegionConfig (fun _ : V ↦ α) D)
      (ManyBody.RegionConfig (fun _ : V ↦ α) D) ℂ} (hK : K.IsHermitian) (hP : K * K = K) :
    conjProduct T D K ≤ conjProduct T D K * conjProduct T D K := by
  let P := piKronecker fun v : {v // v ∈ D} ↦ T v
  have hPH : P.IsHermitian := IsHermitian.piKronecker fun v ↦ hT v
  have hP1 : 1 ≤ P * P := by
    have := (one_le_productOn_mul_self (T := fun v : {v // v ∈ D} ↦ T v) (fun v ↦ hT v) hμ
      (fun v ↦ h1 v) (fun v ↦ h2 v) (Finset.univ : Finset {v // v ∈ D})).1
    simpa only [productOn, Finset.mem_univ, ite_true] using this
  have := star_left_conjugate_le_conjugate hP1 (K * P)
  rw [star_eq_conjTranspose, conjTranspose_mul, hPH.eq, hK.eq, mul_one] at this
  calc conjProduct T D K = P * K * (K * P) := by
        rw [conjProduct, ← mul_assoc, mul_assoc P K K, hP]
    _ ≤ _ := this
    _ = _ := by simp only [conjProduct, P, mul_assoc]

omit [Fintype V] in
/-- If `K ≤ 1` and `1 ≤ (T v)² ≤ μ`, the deformation of `K` by the matrices `T v` is at most
`μ ^ |D|`. -/
theorem conjProduct_le_pow_smul_one {T : V → Matrix α α ℂ} (hT : ∀ v, (T v).IsHermitian) {μ : ℝ}
    (hμ : 0 ≤ μ) (h1 : ∀ v, 1 ≤ T v * T v) (h2 : ∀ v, T v * T v ≤ μ • 1) {D : Finset V}
    {K : Matrix (ManyBody.RegionConfig (fun _ : V ↦ α) D)
      (ManyBody.RegionConfig (fun _ : V ↦ α) D) ℂ} (hK : K ≤ 1) :
    conjProduct T D K ≤ μ ^ D.card • 1 := by
  have hP := star_left_conjugate_le_conjugate hK (piKronecker fun v : {v // v ∈ D} ↦ T v)
  rw [star_eq_conjTranspose, (IsHermitian.piKronecker fun v : {v // v ∈ D} ↦ hT v).eq,
    mul_one] at hP
  refine hP.trans ?_
  have := (one_le_productOn_mul_self (T := fun v : {v // v ∈ D} ↦ T v) (fun v ↦ hT v) hμ
    (fun v ↦ h1 v) (fun v ↦ h2 v) Finset.univ).2
  simpa only [productOn, Finset.mem_univ, ite_true, Finset.card_univ, Fintype.card_coe] using this

theorem place_conjProduct (T : V → Matrix α α ℂ) (D : Finset V)
    (K : Matrix (ManyBody.RegionConfig (fun _ : V ↦ α) D)
      (ManyBody.RegionConfig (fun _ : V ↦ α) D) ℂ) :
    ManyBody.place D (conjProduct T D K) =
      productOn T D * ManyBody.place D K * productOn T D := by
  have h : productOn T D = ManyBody.place (X := fun _ : V ↦ α) D
      (piKronecker fun v : {v // v ∈ D} ↦ T v) := by
    rw [productOn, ManyBody.piKronecker_eq_place (X := fun _ : V ↦ α) (D := D) _
      fun v hv ↦ by simp [hv]]
    congr 2
    funext w
    simp [w.property]
  rw [conjProduct, ManyBody.place_mul, ManyBody.place_mul, h]

/-- **Robustness of the anticommutator bound for two local terms.** Let `K`, `L` be projections on
the regions `D`, `E` with `h k + k h ≥ -c (h + k)`, `c ≥ 0`, let `|D \ E|, |E \ D| ≤ a` and
`|D ∩ E| ≤ b`, and let the `T v` be Hermitian with `1 ≤ (T v)² ≤ μ`. Then the terms conjugated by
the products of `T` satisfy the bound with `μ ^ a ((μ ^ b + 1) c + μ ^ b - 1) / 2` in place of `c`.
For `c = (1 - Δ) / 8 ≤ 1` this is at most the constant `μ ^ a (c + μ ^ b - 1)` of arXiv:1010.3732,
eq. `eq:com-gap-gammadef`, lines 3006–3017. -/
theorem anticommutator_place_deform_nonneg {D E : Finset V}
    {K : Matrix (ManyBody.RegionConfig (fun _ : V ↦ α) D)
      (ManyBody.RegionConfig (fun _ : V ↦ α) D) ℂ}
    {L : Matrix (ManyBody.RegionConfig (fun _ : V ↦ α) E)
      (ManyBody.RegionConfig (fun _ : V ↦ α) E) ℂ}
    (hK : K.IsHermitian) (hKP : K * K = K) (hL : L.IsHermitian) (hLP : L * L = L)
    {T : V → Matrix α α ℂ} (hT : ∀ v, (T v).IsHermitian) {μ c : ℝ} (hμ : 1 ≤ μ) (hc : 0 ≤ c)
    (h1 : ∀ v, 1 ≤ T v * T v) (h2 : ∀ v, T v * T v ≤ μ • 1) {a b : ℕ} (hDE : (D \ E).card ≤ a)
    (hED : (E \ D).card ≤ a) (hb : (D ∩ E).card ≤ b)
    (hpair : 0 ≤ ManyBody.place D K * ManyBody.place E L +
      ManyBody.place E L * ManyBody.place D K +
      c • (ManyBody.place D K + ManyBody.place E L)) :
    0 ≤ ManyBody.place D (conjProduct T D K) * ManyBody.place E (conjProduct T E L) +
        ManyBody.place E (conjProduct T E L) * ManyBody.place D (conjProduct T D K) +
      (μ ^ a * (((μ ^ b + 1) * c + μ ^ b - 1) / 2)) •
        (ManyBody.place D (conjProduct T D K) + ManyBody.place E (conjProduct T E L)) := by
  have hμ0 : 0 ≤ μ := zero_le_one.trans hμ
  have hbound (s : Finset V) {m : ℕ} (hs : s.card ≤ m) :
      productOn T s * productOn T s ≤ μ ^ m • (1 : Matrix (V → α) (V → α) ℂ) :=
    (one_le_productOn_mul_self hT hμ0 h1 h2 s).2.trans
      (smul_le_smul_of_nonneg_right (pow_le_pow_right₀ hμ hs) zero_le_one)
  have hD : productOn T D = productOn T (D \ E) * productOn T (D ∩ E) := by
    rw [productOn_mul_productOn_of_disjoint T (Finset.disjoint_sdiff_inter D E),
      Finset.sdiff_union_inter]
  have hE : productOn T E = productOn T (D ∩ E) * productOn T (E \ D) := by
    rw [(commute_productOn T _ _).eq, Finset.inter_comm,
      productOn_mul_productOn_of_disjoint T (Finset.disjoint_sdiff_inter E D),
      Finset.sdiff_union_inter]
  rw [place_conjProduct, place_conjProduct, hD, hE]
  exact anticommutator_deform_nonneg (ManyBody.isHermitian_place hK)
    (by rw [← ManyBody.place_mul, hKP]) (ManyBody.isHermitian_place hL)
    (by rw [← ManyBody.place_mul, hLP])
    (isHermitian_productOn hT _) (isHermitian_productOn hT _) (isHermitian_productOn hT _)
    (commute_productOn T _ _) (commute_productOn T _ _) (commute_productOn T _ _)
    (ManyBody.commute_of_mem_supportedOperators_of_disjoint
      (productOn_mem_supportedOperators T _) (ManyBody.place_mem_supportedOperators L)
      (Finset.sdiff_disjoint (t := _)))
    (ManyBody.commute_of_mem_supportedOperators_of_disjoint
      (productOn_mem_supportedOperators T _) (ManyBody.place_mem_supportedOperators K)
      (Finset.sdiff_disjoint (t := _)))
    hc (one_le_pow₀ hμ) (one_le_productOn_mul_self hT hμ0 h1 h2 _).1 (hbound _ hb)
    (hbound _ hDE) (hbound _ hED) hpair

end Sites

end TNLean.PEPS
