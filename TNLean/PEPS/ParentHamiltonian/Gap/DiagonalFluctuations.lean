/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.TraceInequality.FalkBruch
public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Gap bounds from diagonal fluctuations

For a Hermitian observable `A`, a ground vector `ψ` and a spectral gap `δ`, the double commutator
bounds `2 δ ‖A ψ‖²` whenever `A ψ` is orthogonal to the whole ground space. For a sum of diagonal
one-site observables bounded by one, each interaction term contributes at most twice its norm
times the square of its support size to the product of the gap and the variance.
For a general diagonal test, local resampling probabilities bound the same quadratic form.
The terms need not annihilate the ground state.
-/

public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS

variable {n : Type*} [Fintype n] [DecidableEq n] {E δ : ℝ}

/-- The variational double commutator inequality, including degenerate ground spaces. -/
theorem gap_mul_norm_sq_le_doubleCommutator {H A : Matrix n n ℂ}
    (hH : H.IsHermitian) (hgap : IsGapped H E δ) (hA : A.IsHermitian)
    {ψ : EuclideanSpace ℂ n} (hψ : ψ ∈ groundSpace H E)
    (ho : toEuclideanLin A ψ ∈ (groundSpace H E)ᗮ) :
    2 * (δ * ‖toEuclideanLin A ψ‖ ^ 2) ≤
      (⟪ψ, toEuclideanLin (doubleCommutator H A) ψ⟫_ℂ).re := by
  let B := H - (E : ℂ) • (1 : Matrix n n ℂ)
  have hB : B.IsHermitian := hH.sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have hker : LinearMap.ker (toEuclideanLin B) = groundSpace H E := by
    rw [← groundSpace_zero, groundSpace_sub_smul_one_self]
  have hzero : toEuclideanLin B ψ = 0 := LinearMap.mem_ker.mp (hker.symm ▸ hψ)
  have hvar := hgap.sub_smul_one_self.mul_norm_sq_le_re_inner hB (hker.symm ▸ ho)
  have heq : doubleCommutator H A = doubleCommutator B A := by
    simp only [doubleCommutator, B, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, sub_sub_sub_cancel_right]
  have sA := isSymmetric_toEuclideanLin_iff.mpr hA
  have sB := isSymmetric_toEuclideanLin_iff.mpr hB
  rw [heq, doubleCommutator, hA.eq]
  simp only [map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply, hzero, map_zero,
    sub_zero, inner_sub_right, ← sA ψ, ← sB ψ, inner_zero_left, zero_sub, sub_neg_eq_add,
    Complex.add_re]
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_left hvar (by norm_num)

private lemma norm_doubleCommutator_le (H A : Matrix n n ℂ) (hA : A.IsHermitian) :
    ‖doubleCommutator H A‖ ≤ 4 * ‖A‖ ^ 2 * ‖H‖ := by
  have comm (B C : Matrix n n ℂ) : ‖B * C - C * B‖ ≤ 2 * ‖B‖ * ‖C‖ :=
    (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq
      (by ring))
  rw [doubleCommutator, hA.eq]
  refine (comm _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (comm H A) (by positivity : 0 ≤ 2 * ‖A‖)).trans_eq
    (by ring)

omit [Fintype n] in
private lemma diagonal_real_hermitian (f : n → ℝ) :
    (diagonal fun x ↦ (f x : ℂ)).IsHermitian :=
  isHermitian_diagonal_iff.mpr fun _ ↦ by simp [IsSelfAdjoint]

private lemma doubleCommutator_diagonal_apply (H : Matrix n n ℂ) (f : n → ℝ) (x y : n) :
    doubleCommutator H (diagonal fun z ↦ (f z : ℂ)) x y =
      -H x y * ((f x - f y : ℝ) : ℂ) ^ 2 := by
  simp only [doubleCommutator, (diagonal_real_hermitian f).eq, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_sub]
  ring

private lemma norm_diagonal_sq (f : n → ℝ) (ψ : EuclideanSpace ℂ n) :
    ‖toEuclideanLin (diagonal fun x ↦ (f x : ℂ)) ψ‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 * f x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]

/-- A centered diagonal test on one sector is perpendicular to the entire span of sectors
when the other sectors have disjoint configuration supports. This applies in particular to
the winding sectors in the bare group-projector example. -/
theorem diagonal_mem_orthogonal_of_disjoint_sectors {ψ : EuclideanSpace ℂ n}
    (f : n → ℝ) (s : Set (EuclideanSpace ℂ n))
    (hdis : ∀ u ∈ s, u ≠ ψ → ∀ x, ψ x = 0 ∨ u x = 0)
    (hcenter : (∑ x, ‖ψ x‖ ^ 2 * f x) = 0) :
    toEuclideanLin (diagonal fun x ↦ (f x : ℂ)) ψ ∈ (Submodule.span ℂ s)ᗮ := by
  rw [← Submodule.span_singleton_le_iff_mem, ← Submodule.isOrtho_iff_le,
    Submodule.isOrtho_comm, Submodule.isOrtho_span]
  intro u hu v hv
  obtain rfl := Set.mem_singleton_iff.mp hv
  rw [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, WithLp.ofLp_toLp, dotProduct]
  by_cases h : u = ψ
  · subst u
    simp only [mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    rw [Finset.sum_congr rfl (fun x _ ↦ mul_comm _ _), hcenter, Complex.ofReal_zero]
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    rcases hdis u hu h x with hx | hx <;> simp [mulVec_diagonal, hx]

/-- **Comparison with a classical Dirichlet form.** For arbitrary diagonal tests, only
transitions between two configurations of nonzero amplitude enter. The Hamiltonian can
have complex entries, arbitrary signs and a degenerate ground space. -/
theorem gap_mul_diagonal_sq_le {H : Matrix n n ℂ} (hH : H.IsHermitian) (hgap : IsGapped H E δ)
    {ψ : EuclideanSpace ℂ n} (hψ : ψ ∈ groundSpace H E) (f : n → ℝ)
    (ho : toEuclideanLin (diagonal fun x ↦ (f x : ℂ)) ψ ∈ (groundSpace H E)ᗮ) :
    2 * (δ * ∑ x, ‖ψ x‖ ^ 2 * f x ^ 2) ≤
      ∑ x, ∑ y, ‖ψ x‖ * ‖ψ y‖ * ‖H x y‖ * (f x - f y) ^ 2 := by
  have h := gap_mul_norm_sq_le_doubleCommutator hH hgap (diagonal_real_hermitian f) hψ ho
  rw [norm_diagonal_sq] at h
  refine h.trans ((Complex.re_le_norm _).trans ?_)
  rw [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, WithLp.ofLp_toLp, dotProduct]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [mulVec, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ le_of_eq ?_)
  rw [doubleCommutator_diagonal_apply, Pi.star_apply]
  simp only [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_star]
  ring

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {S : ι → Finset V} (Φ : Interaction X S)

/-- **Local resampling bound.** Take R to be a block heat-bath kernel multiplied by
a uniform bound on the reciprocal of each nonzero conditional probability. The resulting
bound needs no control on the phase or relative size of the amplitudes. -/
theorem gap_mul_diagonal_sq_le_resampling (hH : Φ.hamiltonian.IsHermitian)
    (hgap : IsGapped Φ.hamiltonian E δ) {ψ : EuclideanSpace ℂ (Config X)}
    (hψ : ψ ∈ groundSpace Φ.hamiltonian E) (f : Config X → ℝ)
    (ho : toEuclideanLin (diagonal fun x ↦ (f x : ℂ)) ψ ∈ (groundSpace Φ.hamiltonian E)ᗮ)
    (R : ι → Config X → Config X → ℝ) (hr : ∀ i x y, 0 ≤ R i x y)
    (hmin : ∀ i x y, ψ x ≠ 0 → ψ y ≠ 0 → (∀ v ∉ S i, x v = y v) → 1 ≤ R i x y) :
    2 * (δ * ∑ x, ‖ψ x‖ ^ 2 * f x ^ 2) ≤
      ∑ i, ‖Φ.term i‖ * ∑ x, ∑ y, ‖ψ x‖ ^ 2 * R i x y * (f x - f y) ^ 2 := by
  let D (i : ι) (x y : Config X) := ‖ψ x‖ ^ 2 * R i x y * (f x - f y) ^ 2
  have hd (i x y) : 0 ≤ D i x y := by unfold D; have := hr i x y; positivity
  have hb (i x y) : ‖ψ x‖ * ‖ψ y‖ * ‖Φ.term i x y‖ * (f x - f y) ^ 2 ≤
      ‖Φ.term i‖ * ((D i x y + D i y x) / 2) := by
    have hn := mul_nonneg (norm_nonneg (Φ.term i))
      (div_nonneg (add_nonneg (hd i x y) (hd i y x)) (by norm_num : (0 : ℝ) ≤ 2))
    by_cases h : Φ.term i x y = 0
    · simpa only [h, norm_zero, mul_zero, zero_mul] using hn
    by_cases hx : ψ x = 0
    · simpa only [hx, norm_zero, zero_mul] using hn
    by_cases hy : ψ y = 0
    · simpa only [hy, norm_zero, mul_zero, zero_mul] using hn
    have he : ∀ v ∉ S i, x v = y v := fun v hv ↦ by
      by_contra hn
      exact h (apply_eq_zero_of_mem_supportedOperators (Φ.mem i) hv hn)
    have hxy := hmin i x y hx hy he
    have hyx := hmin i y x hy hx (fun v hv ↦ (he v hv).symm)
    have hmean : ‖ψ x‖ * ‖ψ y‖ ≤ (‖ψ x‖ ^ 2 * R i x y + ‖ψ y‖ ^ 2 * R i y x) / 2 := by
      nlinarith only [sq_nonneg (‖ψ x‖ - ‖ψ y‖),
        mul_le_mul_of_nonneg_left hxy (sq_nonneg ‖ψ x‖),
        mul_le_mul_of_nonneg_left hyx (sq_nonneg ‖ψ y‖)]
    unfold D
    rw [sub_sq_comm (f y), ← add_mul, mul_div_right_comm, ← mul_assoc ‖Φ.term i‖,
      mul_comm ‖Φ.term i‖]
    gcongr
    exact Matrix.norm_apply_le_l2_opNorm _ _ _
  refine (gap_mul_diagonal_sq_le hH hgap hψ f ho).trans ?_
  calc
    _ ≤ ∑ x, ∑ y, ∑ i, ‖Φ.term i‖ * ((D i x y + D i y x) / 2) := by
      refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
      rw [LocalInteraction.hamiltonian, Matrix.sum_apply]
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) (sq_nonneg _)) ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ hb i x y
    _ = _ := by
      rw [← Finset.sum_product', Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      simp only [Finset.sum_product, D]
      rw [Finset.sum_comm (f := fun y x ↦ ‖ψ x‖ ^ 2 * R i x y * (f x - f y) ^ 2)]
      ring

omit [Fintype ι] in
private lemma norm_doubleCommutator_onSite_le (a : (v : V) → X v → ℝ)
    (ha : ∀ v x, |a v x| ≤ 1) (c : ℝ) (i : ι) :
    ‖doubleCommutator (Φ.term i)
      (diagonal fun x : Config X ↦ ((∑ v, a v (x v) - c : ℝ) : ℂ))‖ ≤
      4 * ((S i).card : ℝ) ^ 2 * ‖Φ.term i‖ := by
  let g (x : Config X) := ∑ v ∈ S i, a v (x v)
  have hg : ‖diagonal fun x ↦ (g x : ℂ)‖ ≤ ((S i).card : ℝ) := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun v _ ↦ ha v (x v)).trans_eq (by simp))
  refine le_trans ?_ ((norm_doubleCommutator_le (Φ.term i) _ (diagonal_real_hermitian g)).trans
    (by gcongr))
  apply le_of_eq
  congr 1
  ext x y
  rw [doubleCommutator_diagonal_apply, doubleCommutator_diagonal_apply]
  by_cases h : Φ.term i x y = 0
  · simp [h]
  have he : ∀ v ∉ S i, x v = y v := fun v hv ↦ by
    by_contra hn
    exact h (apply_eq_zero_of_mem_supportedOperators (Φ.mem i) hv hn)
  have hd : (∑ v, a v (x v)) - (∑ v, a v (y v)) = g x - g y := by
    simp only [g, ← Finset.sum_sub_distrib]
    exact (Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ by rw [he v hv, sub_self]).symm
  rw [sub_sub_sub_cancel_right, hd]

/-- A diagonal sum centered at `c` may be used in a degenerate ground space if its action
on the chosen ground vector is perpendicular to every ground vector. -/
theorem gap_mul_diagonal_fluctuation_le (hH : Φ.hamiltonian.IsHermitian)
    (hgap : IsGapped Φ.hamiltonian E δ) {ψ : EuclideanSpace ℂ (Config X)}
    (hψ : ψ ∈ groundSpace Φ.hamiltonian E)
    (a : (v : V) → X v → ℝ) (ha : ∀ v x, |a v x| ≤ 1) (c : ℝ)
    (ho : toEuclideanLin (diagonal fun x : Config X ↦ ((∑ v, a v (x v) - c : ℝ) : ℂ)) ψ ∈
      (groundSpace Φ.hamiltonian E)ᗮ) :
    δ * (∑ x, ‖ψ x‖ ^ 2 * (∑ v, a v (x v) - c) ^ 2) ≤
      (∑ i, 2 * ((S i).card : ℝ) ^ 2 * ‖Φ.term i‖) * ‖ψ‖ ^ 2 := by
  let f (x : Config X) := ∑ v, a v (x v) - c
  let A := diagonal fun x ↦ (f x : ℂ)
  have he : doubleCommutator Φ.hamiltonian A = ∑ i, doubleCommutator (Φ.term i) A := by
    simp only [LocalInteraction.hamiltonian, doubleCommutator, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
  have h := gap_mul_norm_sq_le_doubleCommutator hH hgap (diagonal_real_hermitian f) hψ ho
  rw [norm_diagonal_sq] at h
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  refine h.trans ((Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_))
  refine (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_apply_le _ _) (norm_nonneg _)).trans ?_
  rw [he]
  have hb := (norm_sum_le Finset.univ (fun i ↦ doubleCommutator (Φ.term i) A)).trans
    (Finset.sum_le_sum fun i _ ↦ norm_doubleCommutator_onSite_le Φ a ha c i)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (norm_nonneg ψ))
    (norm_nonneg ψ)).trans_eq ?_
  rw [← mul_assoc 2, Finset.mul_sum]
  simp_rw [← mul_assoc (2 : ℝ), show (2 : ℝ) * 2 = 4 by norm_num]
  ring

end TNLean.PEPS
