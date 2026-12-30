/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# Double commutator estimates for complex trial functions

Multiplying the entries of an operator by minus half the squared
distance between two values of a profile gives the symmetric double
commutator with the associated diagonal observable. Its expectation
in a ground state tests the gap. For an individual term the expectation
can be estimated by the operator norm and two moments of the profile.

These are project results, with no sign restriction on matrix entries.
-/

@[expose] public section

noncomputable section

open Matrix ManyBody Finset
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

variable {n : Type*} [Fintype n] {H : Matrix n n ℂ}
  {ψ : EuclideanSpace ℂ n} {f : n → ℂ}

namespace EuclideanSpace

/-- Multiply amplitudes by a scalar function of the configuration. -/
def modulate (ψ : EuclideanSpace ℂ n) (f : n → ℂ) : EuclideanSpace ℂ n :=
  WithLp.toLp 2 fun i ↦ f i * ψ i

theorem norm_modulate_conj (ψ : EuclideanSpace ℂ n) (f : n → ℂ) :
    ‖ψ.modulate (fun i ↦ conj (f i))‖ = ‖ψ.modulate f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.norm_sq_eq, modulate]

end EuclideanSpace

namespace Matrix

/-- The double commutator of `H` with a complex diagonal profile,
averaged with the one for its conjugate and divided by two. -/
def dirichletKernel (H : Matrix n n ℂ) (f : n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ -((‖f i - f j‖ ^ 2 : ℝ) : ℂ) / 2 * H i j

omit [Fintype n] in
theorem dirichletKernel_sum {ι : Type*} [Fintype ι] (A : ι → Matrix n n ℂ) (f : n → ℂ) :
    (∑ t, A t).dirichletKernel f = ∑ t, (A t).dirichletKernel f := by
  ext i j
  simp only [dirichletKernel, Matrix.sum_apply, Matrix.of_apply, mul_sum]

omit [Fintype n] in
theorem dirichletKernel_sub_smul_one [DecidableEq n] (H : Matrix n n ℂ) (c : ℂ) (f : n → ℂ) :
    (H - c • 1).dirichletKernel f = H.dirichletKernel f := by
  ext i j
  by_cases h : i = j <;> simp [dirichletKernel, Matrix.one_apply, h]

omit [Fintype n] in
theorem dirichletKernel_sub_const (H : Matrix n n ℂ) (f : n → ℂ) (c : ℂ) :
    H.dirichletKernel (fun i ↦ f i - c) = H.dirichletKernel f := by
  ext i j
  simp [dirichletKernel]

variable [DecidableEq n]

private theorem inner_expansion (H : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) :
    ⟪x, toEuclideanLin H y⟫_ℂ = ∑ i, ∑ j, H i j * y j * conj (x i) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (H *ᵥ y.ofLp) ⬝ᵥ star x.ofLp = _
  simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, sum_mul]

/-- Exact energy identity. The last two terms vanish when `H` and its
adjoint annihilate `ψ`. -/
theorem inner_dirichletKernel (H : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) (f : n → ℂ) :
    let x := ψ.modulate f
    let y := ψ.modulate (fun i ↦ conj (f i))
    let w := ψ.modulate (fun i ↦ (‖f i‖ ^ 2 : ℝ))
    2 * ⟪ψ, toEuclideanLin (H.dirichletKernel f) ψ⟫_ℂ =
      ⟪x, toEuclideanLin H x⟫_ℂ + ⟪y, toEuclideanLin H y⟫_ℂ -
        ⟪ψ, toEuclideanLin H w⟫_ℂ - ⟪w, toEuclideanLin H ψ⟫_ℂ := by
  simp only [inner_expansion, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  simp only [dirichletKernel, Matrix.of_apply, EuclideanSpace.modulate, WithLp.ofLp_toLp,
    map_mul, starRingEnd_self_apply, Complex.sq_norm, ← Complex.mul_conj,
    map_sub]
  ring


private theorem abs_re_inner_le (H : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) :
    |(⟪x, toEuclideanLin H y⟫_ℂ).re| ≤ ‖H‖ * ‖x‖ * ‖y‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [mul_comm ‖H‖, mul_assoc]
  exact mul_le_mul_of_nonneg_left (l2_opNorm_mulVec H y.ofLp) (norm_nonneg _)

/-- A single term is controlled by the second and fourth moments of
the profile. The term need not be Hermitian. -/
theorem re_inner_dirichletKernel_le (H : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) (f : n → ℂ) :
    (⟪ψ, toEuclideanLin (H.dirichletKernel f) ψ⟫_ℂ).re ≤
      ‖H‖ * (‖ψ.modulate f‖ ^ 2 + ‖ψ‖ * ‖ψ.modulate (fun i ↦ (‖f i‖ ^ 2 : ℝ))‖) := by
  let x := ψ.modulate f
  let y := ψ.modulate (fun i ↦ conj (f i))
  let w := ψ.modulate (fun i ↦ (‖f i‖ ^ 2 : ℝ))
  have he := congrArg Complex.re (inner_dirichletKernel H ψ f)
  rw [two_mul, Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.add_re] at he
  have hy := (abs_le.mp (abs_re_inner_le H y y)).2
  rw [show ‖y‖ = ‖x‖ from ψ.norm_modulate_conj f] at hy
  change _ ≤ ‖H‖ * (‖x‖ ^ 2 + ‖ψ‖ * ‖w‖)
  change _ = (⟪x, toEuclideanLin H x⟫_ℂ).re + (⟪y, toEuclideanLin H y⟫_ℂ).re -
    (⟪ψ, toEuclideanLin H w⟫_ℂ).re - (⟪w, toEuclideanLin H ψ⟫_ℂ).re at he
  linarith only [he, (abs_le.mp (abs_re_inner_le H x x)).2, hy,
    (abs_le.mp (abs_re_inner_le H ψ w)).1, (abs_le.mp (abs_re_inner_le H w ψ)).1]

/-- If a term and its adjoint annihilate the reference vector only
the second moment is needed. -/
theorem re_inner_dirichletKernel_le_of_ker (hH : H.IsHermitian)
    (hψ : toEuclideanLin H ψ = 0) (f : n → ℂ) :
    (⟪ψ, toEuclideanLin (H.dirichletKernel f) ψ⟫_ℂ).re ≤ ‖H‖ * ‖ψ.modulate f‖ ^ 2 := by
  have he := inner_dirichletKernel H ψ f
  dsimp only at he
  rw [← (isSymmetric_toEuclideanLin_iff.mpr hH) ψ, hψ, inner_zero_left, inner_zero_right,
    sub_zero, sub_zero] at he
  have hu := congrArg Complex.re he
  rw [two_mul, Complex.add_re, Complex.add_re] at hu
  have hy := (abs_le.mp (abs_re_inner_le H (ψ.modulate (fun i ↦ conj (f i)))
    (ψ.modulate (fun i ↦ conj (f i))))).2
  rw [ψ.norm_modulate_conj f] at hy
  linarith only [hu, (abs_le.mp (abs_re_inner_le H (ψ.modulate f) (ψ.modulate f))).2, hy]

end Matrix

/-- A diagonal fluctuation and its conjugate give a real variational
bound even if the Hamiltonian has complex off-diagonal entries. -/
theorem ManyBody.IsGapped.mul_norm_sq_le_dirichletKernel [DecidableEq n] {E Δ : ℝ}
    (hg : IsGapped H E Δ) (hH : H.IsHermitian) (hψ : ψ ∈ groundSpace H E)
    (hf : ψ.modulate f ∈ (groundSpace H E)ᗮ)
    (hc : ψ.modulate (fun i ↦ conj (f i)) ∈ (groundSpace H E)ᗮ) :
    Δ * ‖ψ.modulate f‖ ^ 2 ≤ (⟪ψ, toEuclideanLin (H.dirichletKernel f) ψ⟫_ℂ).re := by
  let A := H - (E : ℂ) • 1
  have hA : A.IsHermitian := hH.sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  rw [groundSpace_eq_ker] at hf hc hψ
  have hx := hg.sub_smul_one_self.mul_norm_sq_le_re_inner hA hf
  have hy := hg.sub_smul_one_self.mul_norm_sq_le_re_inner hA hc
  rw [ψ.norm_modulate_conj f] at hy
  have he := inner_dirichletKernel A ψ f
  have h₀ : toEuclideanLin A ψ = 0 := hψ
  dsimp only at he
  rw [← (isSymmetric_toEuclideanLin_iff.mpr hA) ψ, h₀, inner_zero_left, inner_zero_right,
    sub_zero, sub_zero, show A.dirichletKernel f = _ from dirichletKernel_sub_smul_one H _ f]
    at he
  have hu := congrArg Complex.re he
  rw [two_mul, Complex.add_re, Complex.add_re] at hu
  unfold A at hu
  linarith only [hx, hy, hu]
