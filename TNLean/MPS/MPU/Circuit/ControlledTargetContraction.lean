/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Norm.MatrixKroneckerContraction
public import QICLean.Analysis.Norm.MatrixToEuclidean
public import TNLean.MPS.Tensor.VaryingBond.IsometricChain
public import TNLean.MPS.Tensor.VaryingBond.MinimalPhysicalCuts

/-!
# Contractive evaluation of normalized operator coefficients

After normalization, the coefficient tensor of a finite unitary has an
open-boundary representation of the original bond bound, with every letter
a contraction. In an approximate matrix-vector contraction, the matrix
and vector errors accumulate according to a scalar recurrence. When the
step errors are sufficiently small, that recurrence gives a bound linear
in the length of the chain.

Source: the contraction estimate in Proposition `prop:controlled-approx`
of `docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace MPUCircuit

private theorem operatorCoefficientTensor_dotProduct_self {d N : ℕ}
    (U : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (hU : U ∈ unitaryGroup (Fin N → Fin d) ℂ) :
    star (operatorCoefficientTensor U) ⬝ᵥ operatorCoefficientTensor U = (d : ℂ) ^ N := by
  let e : (Fin N → Fin (d * d)) ≃ (Fin N → Fin d) × (Fin N → Fin d) :=
    (Equiv.piCongrRight fun _ : Fin N ↦ (finProdFinEquiv (m := d) (n := d)).symm).trans
      (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ ↦ Fin d) (fun _ ↦ Fin d))
  have he (σ : Fin N → Fin (d * d)) : operatorCoefficientTensor U σ = U (e σ).1 (e σ).2 := rfl
  calc
    _ = ∑ z : (Fin N → Fin d) × (Fin N → Fin d), star (U z.1 z.2) * U z.1 z.2 := by
      exact Fintype.sum_equiv e _ _ fun σ ↦ by simp only [Pi.star_apply, he]
    _ = trace (Uᴴ * U) := by
      simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
      exact Finset.sum_comm
    _ = _ := by
      rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU]
      simp only [Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

private theorem isometricLetter_l2_opNorm_le_one {r s d : ℕ}
    (A : Fin d → Matrix (Fin r) (Fin s) ℂ) (hA : ∑ i, (A i)ᴴ * A i = 1) (i : Fin d) :
    ‖A i‖ ≤ 1 := by
  let Z : Matrix (Fin d × Fin r) (Fin s) ℂ := Matrix.of fun ia c ↦ A ia.1 ia.2 c
  have hZ : Z.IsIsometry := by
    change Zᴴ * Z = 1
    ext a b
    have hab := congrArg (fun M : Matrix (Fin s) (Fin s) ℂ ↦ M a b) hA
    simpa only [Z, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type] using hab
  have h := l2_opNorm_submatrix_le_of_injective Z
    (r := fun p : Fin r ↦ (i, p)) (c := id)
    (fun _ _ hpq ↦ congrArg Prod.snd hpq) Function.injective_id
  exact h.trans hZ.l2_opNorm_le_one

/-- The normalized coefficient tensor of a finite unitary has a contractive
open-boundary representation of the same bond bound. This is the canonical
representation step of Proposition `prop:controlled-approx` in
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem exists_contractive_normalized_operator_coeff {d n D : ℕ}
    (hd : 0 < d) (U : Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ)
    (hU : U ∈ unitaryGroup (Fin (n + 1) → Fin d) ℂ)
    (A : OBCChainTensor (d * d) D (n + 1)) (hA : A.coeff = operatorCoefficientTensor U) :
    ∃ B : OBCChainTensor (d * d) D (n + 1),
      B.coeff = ((Real.sqrt ((d : ℝ) ^ (n + 1)))⁻¹ : ℝ) • operatorCoefficientTensor U ∧
      (∀ k, B.bondDim k ≤ A.bondDim k) ∧ ∀ k j, ‖B.tensor k j‖ ≤ 1 := by
  let c : ℝ := (Real.sqrt ((d : ℝ) ^ (n + 1)))⁻¹
  let B := A.smulSite 0 (c : ℂ)
  have hc : B.coeff = (c : ℂ) • operatorCoefficientTensor U := by
    rw [show B = A.smulSite 0 (c : ℂ) from rfl, OBCChainTensor.coeff_smulSite, hA]
  have hpos : 0 < (d : ℝ) ^ (n + 1) := pow_pos (by exact_mod_cast hd) _
  have hsqrt : (Real.sqrt ((d : ℝ) ^ (n + 1))) ^ 2 = (d : ℝ) ^ (n + 1) :=
    Real.sq_sqrt hpos.le
  have hscale : c ^ 2 * (d : ℝ) ^ (n + 1) = 1 := by
    dsimp [c]
    rw [inv_pow, hsqrt, inv_mul_cancel₀ hpos.ne']
  have hB : star B.coeff ⬝ᵥ B.coeff = 1 := by
    rw [hc, star_smul, dotProduct_smul, smul_dotProduct,
      operatorCoefficientTensor_dotProduct_self U hU]
    simpa only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul, ← mul_assoc, ← pow_two,
      ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_one]
      using congrArg Complex.ofReal hscale
  obtain ⟨C, hC, hbond, hletters⟩ := B.exists_isometric_coeff_eq_of_norm hB
  refine ⟨C, ?_, hbond, fun k j ↦ isometricLetter_l2_opNorm_le_one _ (hletters k) j⟩
  rw [hC, hc]
  rfl

/-- Error in one perturbed contraction, including an inexact matrix–vector
product. The reference input has norm at most one. -/
theorem norm_approximateContraction_step_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A B : Matrix m n ℂ)
    (x y : EuclideanSpace ℂ n) (y' : EuclideanSpace ℂ m) {δ η : ℝ}
    (hδ : 0 ≤ δ) (hA : ‖A‖ ≤ 1) (hB : ‖B - A‖ ≤ δ) (hx : ‖x‖ ≤ 1)
    (hy : ‖y' - toEuclideanLin B y‖ ≤ η) :
    ‖y' - toEuclideanLin A x‖ ≤ (1 + δ) * ‖y - x‖ + (δ + η) := by
  classical
  have hBNorm : ‖B‖ ≤ 1 + δ := by
    calc
      ‖B‖ = ‖(B - A) + A‖ := by rw [sub_add_cancel]
      _ ≤ ‖B - A‖ + ‖A‖ := norm_add_le _ _
      _ ≤ 1 + δ := by linarith
  have hsplit : y' - toEuclideanLin A x =
      (y' - toEuclideanLin B y) +
        (toEuclideanLin B (y - x) + toEuclideanLin (B - A) x) := by
    rw [map_sub, map_sub, LinearMap.sub_apply]
    abel
  have hvec := (norm_toEuclideanLin_apply_le B (y - x)).trans
    (mul_le_mul_of_nonneg_right hBNorm (norm_nonneg _))
  have hmat := (norm_toEuclideanLin_apply_le (B - A) x).trans
    ((mul_le_mul hB hx (norm_nonneg _) hδ).trans (mul_one δ).le)
  rw [hsplit]
  calc
    _ ≤ η + ((1 + δ) * ‖y - x‖ + δ) :=
      (norm_add_le _ _).trans (add_le_add hy ((norm_add_le _ _).trans (add_le_add hvec hmat)))
    _ = _ := by ring

/-- A sequence of rectangular contractions has stable matrix-vector evaluation.
The matrix perturbation at each step is at most `δ` and the arithmetic error
in the updated vector is at most `η`. The bound applies to each partial
contraction, with no lower bound on singular values. -/
theorem norm_approximateContraction_sub_le {β : ℕ → Type*}
    [∀ k, Fintype (β k)] [∀ k, DecidableEq (β k)]
    (A B : (i : ℕ) → Matrix (β (i + 1)) (β i) ℂ)
    (x y : (i : ℕ) → EuclideanSpace ℂ (β i))
    {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i - A i‖ ≤ δ)
    (h0 : y 0 = x 0) (hx0 : ‖x 0‖ ≤ 1)
    (hx : ∀ i, x (i + 1) = toEuclideanLin (A i) (x i))
    (hy : ∀ i, ‖y (i + 1) - toEuclideanLin (B i) (y i)‖ ≤ η) (N : ℕ) :
    ‖y N - x N‖ ≤ (δ + η) * N * (1 + δ) ^ N := by
  have hxNorm (i : ℕ) : ‖x i‖ ≤ 1 := by
    induction i with
    | zero => exact hx0
    | succ i ih =>
      rw [hx i]
      exact (norm_toEuclideanLin_apply_le_of_norm_le_one (hA i) _).trans ih
  induction N with
  | zero => simp [h0]
  | succ N ih =>
    let e := (δ + η) * (N : ℝ) * (1 + δ) ^ N
    calc
      ‖y (N + 1) - x (N + 1)‖ ≤ (1 + δ) * e + (δ + η) := by
        rw [hx N]
        exact (norm_approximateContraction_step_le (A N) (B N) (x N) (y N) _
          hδ (hA N) (hB N) (hxNorm N) (hy N)).trans
            (add_le_add (mul_le_mul_of_nonneg_left ih (by positivity)) le_rfl)
      _ = (δ + η) * N * (1 + δ) ^ (N + 1) + (δ + η) := by
        rw [pow_succ]
        dsimp only [e]
        ring
      _ ≤ (δ + η) * (N + 1 : ℕ) * (1 + δ) ^ (N + 1) := by
        have hp : 1 ≤ (1 + δ) ^ (N + 1) := one_le_pow₀ (by linarith)
        conv_rhs => rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_mul]
        exact add_le_add le_rfl (le_mul_of_one_le_right (add_nonneg hδ hη) hp)

/-- For entrywise letter errors bounded by `κ` and bond dimensions bounded
by `D`, the absolute error of each approximate partial contraction is at most
`exp 1 * (Dκ + η) * N` once `N Dκ ≤ 1`. Here `η` bounds one vector
arithmetic update in the Euclidean norm. -/
theorem norm_approximateContraction_sub_le_of_entrywise {b : ℕ → ℕ} {D : ℕ}
    (hb : ∀ i, b i ≤ D) (A B : (i : ℕ) → Matrix (Fin (b (i + 1))) (Fin (b i)) ℂ)
    (x y : (i : ℕ) → EuclideanSpace ℂ (Fin (b i)))
    {κ η : ℝ} (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i j k, ‖B i j k - A i j k‖ ≤ κ)
    (h0 : y 0 = x 0) (hx0 : ‖x 0‖ ≤ 1)
    (hx : ∀ i, x (i + 1) = toEuclideanLin (A i) (x i))
    (hy : ∀ i, ‖y (i + 1) - toEuclideanLin (B i) (y i)‖ ≤ η)
    (N : ℕ) (hsmall : N * ((D : ℝ) * κ) ≤ 1) :
    ‖y N - x N‖ ≤ ((D : ℝ) * κ + η) * N * Real.exp 1 := by
  let δ : ℝ := (D : ℝ) * κ
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hnorm (i : ℕ) : ‖B i - A i‖ ≤ δ := by
    have hcard : Real.sqrt (Fintype.card (Fin (b (i + 1))) * Fintype.card (Fin (b i))) ≤ D := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg D)]
      apply Real.sqrt_le_sqrt
      simp only [Fintype.card_fin, pow_two]
      have h₁ : (b (i + 1) : ℝ) ≤ D := by exact_mod_cast hb (i + 1)
      have h₂ : (b i : ℝ) ≤ D := by exact_mod_cast hb i
      exact mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hentry : (open scoped Matrix.Norms.Elementwise in ‖B i - A i‖) ≤ κ :=
      (Matrix.norm_le_iff hκ).mpr (hB i)
    exact (l2_opNorm_le_sqrt_card_mul_norm (B i - A i)).trans
      (mul_le_mul hcard hentry (open scoped Matrix.Norms.Elementwise in norm_nonneg _)
        (Nat.cast_nonneg _))
  have hpow : (1 + δ) ^ N ≤ Real.exp 1 := by
    calc
      _ ≤ Real.exp δ ^ N :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp δ]) N
      _ = Real.exp (N * δ) := (Real.exp_natCast_mul N δ).symm
      _ ≤ _ := Real.exp_le_exp.mpr hsmall
  have hstep : ‖y N - x N‖ ≤ (δ + η) * N * (1 + δ) ^ N :=
    norm_approximateContraction_sub_le (β := fun i ↦ Fin (b i)) A B x y
      hδ hη hA hnorm h0 hx0 hx hy N
  exact hstep.trans (mul_le_mul_of_nonneg_left hpow
    (mul_nonneg (add_nonneg hδ hη) (Nat.cast_nonneg _)))

end MPUCircuit
