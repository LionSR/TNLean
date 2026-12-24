/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Chiral Gaussian fermionic PEPS

**Sources.** Cirac, Pérez-García, Schuch, Verstraete 2021 (arXiv:2011.12127), Appendix A,
"Free fermionic and chiral PEPS", `Papers/2011.12127/TN-Review-main.tex` lines 2536–2573;
Wahl, Haßler, Tu, Cirac, Schuch 2014 (arXiv:1405.0447, Phys. Rev. B 90, 115133),
`References/1405.0447/resubmit_v05.tex` lines 170–342, 776–788, 1029–1042;
Wahl, Tu, Schuch, Cirac 2013 (arXiv:1308.0316, Phys. Rev. Lett. 111, 236805).

Formalizes real and momentum-space fermionic covariance matrices, Gaussian PEPS Schur-complement
contractions with skew-symmetry / anti-Hermiticity and purity preservation (`γ_out² = -1`),
the `χ = 1` chiral Gaussian fermionic PEPS `Γ(lam)` (`lam ∈ (0, 1)`) and anti-Hermitian inverse
bond covariance `ω(k) = G_ω(k)⁻¹ = -G_ω(k)`, the exact determinant `det (Z(lam) + ω(k))` and its
vanishing locus `(2πℤ)²`, the closed-form Bloch physical covariance (matching arXiv:1405.0447
`eq:dx`–`eq:dz` at `lam = 1/2`), purity away from `(2πℤ)²`, the topological sign flip across
`(0, 0), (π, 0), (0, π), (π, π)`, continuity at `(0, 0)`, and non-differentiability of `d_x` and
`d_y` at `(0, 0)`.

**Local fix (bond-covariance sign):** Appendix A of arXiv:2011.12127 (`TN-Review-main.tex`
lines 2548–2549) omits the off-diagonal minus sign in each `2 × 2` block of `ω(k)`, printing a
Hermitian matrix squaring to `+1` rather than `-1`. `chiralBondCov` uses the anti-Hermitian
inverse bond covariance `ω(k) = -G_ω(k)` of arXiv:1405.0447 (`resubmit_v05.tex` lines 198–208),
which satisfies `ω(k)ᴴ = -ω(k)` and `ω(k)² = -1` and reproduces the printed Bloch vector. See
`docs/paper-gaps/rmp_chiral_gaussian_peps_bond_sign.tex`.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

namespace TNLean.PEPS

/-! ### Fermionic covariance matrices and Schur-complement contraction -/

section Covariance

variable {ι m v : Type*} [Fintype ι] [DecidableEq ι] [Fintype v] [DecidableEq v]

/-- Real Majorana covariance matrix: `Γᵀ = -Γ` and `1 - Γ * Γᵀ ≥ 0`.
Source: arXiv:1405.0447, lines 172–174; arXiv:2011.12127, lines 2538–2544. -/
def IsFermionicCovariance (Γ : Matrix ι ι ℝ) : Prop :=
  Γᵀ = -Γ ∧ (1 - Γ * Γᵀ).PosSemidef

/-- Pure real Majorana covariance matrix: `Γᵀ = -Γ` and `Γ² = -1`.
Source: arXiv:2011.12127, line 2544; arXiv:1405.0447, line 174. -/
def IsPureFermionicCovariance (Γ : Matrix ι ι ℝ) : Prop :=
  Γᵀ = -Γ ∧ Γ ^ 2 = -1

/-- Every pure real covariance matrix satisfies `Γ * Γᵀ = 1` and `IsFermionicCovariance`.
Source: arXiv:1405.0447, line 174. -/
theorem IsPureFermionicCovariance.isFermionicCovariance {Γ : Matrix ι ι ℝ}
    (h : IsPureFermionicCovariance Γ) : Γ * Γᵀ = 1 ∧ IsFermionicCovariance Γ := by
  have hmul : Γ * Γᵀ = 1 := by rw [h.1, Matrix.mul_neg, ← sq, h.2, neg_neg]
  exact ⟨hmul, h.1, by rw [hmul, sub_self]; exact Matrix.PosSemidef.zero⟩

/-- Momentum-space fermionic covariance matrix: `Gᴴ = -G` and `1 - G * Gᴴ ≥ 0`.
Source: arXiv:1405.0447, lines 187–195, 1030–1050. -/
def IsMomentumFermionicCovariance (G : Matrix ι ι ℂ) : Prop :=
  Gᴴ = -G ∧ (1 - G * Gᴴ).PosSemidef

/-- Pure momentum-space fermionic covariance matrix: `Gᴴ = -G` and `G² = -1`.
Source: arXiv:1405.0447, lines 188–195; arXiv:2011.12127, lines 2544–2552. -/
def IsPureMomentumCovariance (G : Matrix ι ι ℂ) : Prop :=
  Gᴴ = -G ∧ G ^ 2 = -1

/-- Every pure momentum-space covariance satisfies `G * Gᴴ = 1` and
`IsMomentumFermionicCovariance`. Source: arXiv:1405.0447, lines 188–195. -/
theorem IsPureMomentumCovariance.isMomentumFermionicCovariance {G : Matrix ι ι ℂ}
    (h : IsPureMomentumCovariance G) : G * Gᴴ = 1 ∧ IsMomentumFermionicCovariance G := by
  have hmul : G * Gᴴ = 1 := by rw [h.1, Matrix.mul_neg, ← sq, h.2, neg_neg]
  exact ⟨hmul, h.1, by rw [hmul, sub_self]; exact Matrix.PosSemidef.zero⟩

private theorem schur_sq_eq_neg_one_aux [Fintype m] [DecidableEq m] {R : Type*} [CommRing R]
    (A : Matrix m m R) (B : Matrix m v R) (C : Matrix v m R) (D ω : Matrix v v R)
    (hΓ : (Matrix.fromBlocks A B (-C) D) ^ 2 = -1)
    (hω : ω ^ 2 = -1) (hM : IsUnit (D + ω).det) :
    (A + B * (D + ω)⁻¹ * C) ^ 2 = -1 := by
  have hneg1 : (-1 : Matrix (m ⊕ v) (m ⊕ v) R) = Matrix.fromBlocks (-1) 0 0 (-1) := by
    simp only [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, neg_zero]
  rw [sq, Matrix.fromBlocks_multiply, hneg1] at hΓ
  have h11 : A * A + -(B * C) = -1 := by simpa [Matrix.mul_neg] using congrArg toBlocks₁₁ hΓ
  have h21 : -(C * A) + -(D * C) = 0 := by
    simpa [Matrix.mul_neg, Matrix.neg_mul] using congrArg toBlocks₂₁ hΓ
  have h22 : -(C * B) + D * D = -1 := by simpa [Matrix.neg_mul] using congrArg toBlocks₂₂ hΓ
  have hAA : A * A = B * C - 1 := by
    calc A * A = (A * A + -(B * C)) + B * C := by abel
      _ = B * C - 1 := by rw [h11]; abel
  have hAB : A * B = -(B * D) := eq_neg_of_add_eq_zero_left (congrArg toBlocks₁₂ hΓ)
  have hCA : C * A = -(D * C) :=
    eq_neg_of_add_eq_zero_left (neg_eq_zero.mp (by rw [neg_add]; exact h21))
  have hCB : C * B = D * D - ω * ω := by
    have hω2 : ω * ω = -1 := by simpa [sq] using hω
    calc C * B = D * D - (-(C * B) + D * D) := by abel
      _ = D * D - ω * ω := by rw [h22, hω2]
  set M : Matrix v v R := D + ω
  have hMinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
  have hMmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  have hmid : -(D * M⁻¹) - M⁻¹ * D + M⁻¹ * (D * D - ω * ω) * M⁻¹ + 1 = 0 := by
    have hstep := congrArg (fun X => M⁻¹ * X * M⁻¹)
      (show -(M * D) - D * M + (D * D - ω * ω) + M * M = 0 by
        simp only [M, Matrix.mul_add, Matrix.add_mul]; abel)
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul] at hstep
    rw [show M⁻¹ * (M * D) * M⁻¹ = D * M⁻¹ by
          rw [← Matrix.mul_assoc M⁻¹ M D, hMinv, Matrix.one_mul],
        show M⁻¹ * (D * M) * M⁻¹ = M⁻¹ * D by
          rw [← Matrix.mul_assoc, Matrix.mul_assoc (M⁻¹ * D) M M⁻¹, hMmul, Matrix.mul_one],
        show M⁻¹ * (M * M) * M⁻¹ = 1 by
          rw [← Matrix.mul_assoc M⁻¹ M M, hMinv, Matrix.one_mul, hMmul]] at hstep
    simpa only [Matrix.mul_sub, Matrix.sub_mul] using hstep
  calc (A + B * M⁻¹ * C) ^ 2
      = A * A + (A * B) * M⁻¹ * C + B * M⁻¹ * (C * A) +
          B * M⁻¹ * (C * B) * M⁻¹ * C := by
        simp only [sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
    _ = -1 + B * (-(D * M⁻¹) - M⁻¹ * D + M⁻¹ * (D * D - ω * ω) * M⁻¹ + 1) * C := by
        rw [hAA, hAB, hCA, hCB]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    _ = -1 := by rw [hmid, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- Real Gaussian PEPS Schur-complement contraction `A + B * (D + ω)⁻¹ * Bᵀ`.
Source: arXiv:2011.12127, line 2546; arXiv:1405.0447, line 781. -/
noncomputable def gaussianSchurReal
    (A : Matrix m m ℝ) (B : Matrix m v ℝ) (D ω : Matrix v v ℝ) : Matrix m m ℝ :=
  A + B * (D + ω)⁻¹ * Bᵀ

/-- Skew-symmetry of `gaussianSchurReal`. Source: arXiv:2011.12127, line 2546. -/
theorem gaussianSchurReal_transpose
    {A : Matrix m m ℝ} {B : Matrix m v ℝ} {D ω : Matrix v v ℝ}
    (hA : Aᵀ = -A) (hD : Dᵀ = -D) (hω : ωᵀ = -ω) (hM : IsUnit (D + ω).det) :
    (gaussianSchurReal A B D ω)ᵀ = -gaussianSchurReal A B D ω := by
  have hinv : (-(D + ω))⁻¹ = -(D + ω)⁻¹ := Matrix.inv_eq_right_inv
    (by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv (D + ω) hM])
  simp only [gaussianSchurReal, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hA, hD, hω]
  rw [← neg_add, hinv, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc]; abel

/-- Purity preservation of `gaussianSchurReal`. Source: arXiv:2011.12127, lines 2540–2546. -/
theorem gaussianSchurReal_sq_eq_neg_one [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {B : Matrix m v ℝ} {D ω : Matrix v v ℝ}
    (hΓ : (Matrix.fromBlocks A B (-Bᵀ) D) ^ 2 = -1)
    (hω : ω ^ 2 = -1) (hM : IsUnit (D + ω).det) :
    (gaussianSchurReal A B D ω) ^ 2 = -1 :=
  schur_sq_eq_neg_one_aux A B Bᵀ D ω hΓ hω hM

/-- Real Schur-complement contraction preserves `IsPureFermionicCovariance`.
Source: arXiv:2011.12127, lines 2540–2546. -/
theorem gaussianSchurReal_isPureFermionicCovariance [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {B : Matrix m v ℝ} {D ω : Matrix v v ℝ}
    (hΓ : IsPureFermionicCovariance (Matrix.fromBlocks A B (-Bᵀ) D))
    (hω : IsPureFermionicCovariance ω) (hM : IsUnit (D + ω).det) :
    IsPureFermionicCovariance (gaussianSchurReal A B D ω) := by
  have hT : Matrix.fromBlocks Aᵀ (-B) Bᵀ Dᵀ = Matrix.fromBlocks (-A) (-B) Bᵀ (-D) := by
    simpa [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg] using hΓ.1
  exact ⟨gaussianSchurReal_transpose (congrArg toBlocks₁₁ hT)
    (congrArg toBlocks₂₂ hT) hω.1 hM, gaussianSchurReal_sq_eq_neg_one hΓ.2 hω.2 hM⟩

/-- Momentum-space Gaussian Schur-complement contraction `A + B * (D + ω)⁻¹ * Bᴴ`.
Source: arXiv:2011.12127, line 2546; arXiv:1405.0447, lines 198, 781, 1041. -/
noncomputable def gaussianSchur
    (A : Matrix m m ℂ) (B : Matrix m v ℂ) (D ω : Matrix v v ℂ) : Matrix m m ℂ :=
  A + B * (D + ω)⁻¹ * Bᴴ

/-- Anti-Hermiticity of `gaussianSchur`. Source: arXiv:1405.0447, lines 198, 1041–1050. -/
theorem gaussianSchur_conjTranspose
    {A : Matrix m m ℂ} {B : Matrix m v ℂ} {D ω : Matrix v v ℂ}
    (hA : Aᴴ = -A) (hD : Dᴴ = -D) (hω : ωᴴ = -ω) (hM : IsUnit (D + ω).det) :
    (gaussianSchur A B D ω)ᴴ = -gaussianSchur A B D ω := by
  have hinv : (-(D + ω))⁻¹ = -(D + ω)⁻¹ := Matrix.inv_eq_right_inv
    (by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv (D + ω) hM])
  simp only [gaussianSchur, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_nonsing_inv, hA, hD, hω]
  rw [← neg_add, hinv, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc]; abel

/-- Purity preservation of `gaussianSchur`. Source: arXiv:1405.0447, line 198. -/
theorem gaussianSchur_sq_eq_neg_one [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} {B : Matrix m v ℂ} {D ω : Matrix v v ℂ}
    (hΓ : (Matrix.fromBlocks A B (-Bᴴ) D) ^ 2 = -1)
    (hω : ω ^ 2 = -1) (hM : IsUnit (D + ω).det) :
    (gaussianSchur A B D ω) ^ 2 = -1 :=
  schur_sq_eq_neg_one_aux A B Bᴴ D ω hΓ hω hM

/-- Momentum-space Schur-complement contraction preserves `IsPureMomentumCovariance`.
Source: arXiv:1405.0447, lines 188–208. -/
theorem gaussianSchur_isPureMomentumCovariance [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} {B : Matrix m v ℂ} {D ω : Matrix v v ℂ}
    (hΓ : IsPureMomentumCovariance (Matrix.fromBlocks A B (-Bᴴ) D))
    (hω : IsPureMomentumCovariance ω) (hM : IsUnit (D + ω).det) :
    IsPureMomentumCovariance (gaussianSchur A B D ω) := by
  have hH : Matrix.fromBlocks Aᴴ (-B) Bᴴ Dᴴ = Matrix.fromBlocks (-A) (-B) Bᴴ (-D) := by
    simpa [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg] using hΓ.1
  exact ⟨gaussianSchur_conjTranspose (congrArg toBlocks₁₁ hH)
    (congrArg toBlocks₂₂ hH) hω.1 hM, gaussianSchur_sq_eq_neg_one hΓ.2 hω.2 hM⟩

end Covariance

/-! ### The Wahl–Tu–Schuch–Cirac chiral Gaussian PEPS (`χ = 1`) -/

/-- Physical block `X(lam)`. Source: arXiv:2011.12127, lines 2558–2561; arXiv:1405.0447,
lines 283–286. -/
def chiralX (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1 - 2 * lam; -1 + 2 * lam, 0]

/-- Physical-to-virtual block `Y(lam)`. Source: arXiv:2011.12127, lines 2562–2565;
arXiv:1405.0447, lines 287–290. -/
noncomputable def chiralY (lam : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Real.sqrt (lam - lam ^ 2) • !![1, -1, 0, -Real.sqrt 2; -1, -1, -Real.sqrt 2, 0]

/-- Virtual block `Z(lam)`. Source: arXiv:2011.12127, lines 2566–2571; arXiv:1405.0447,
lines 291–296. -/
noncomputable def chiralZ (lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1 - lam, -(lam / Real.sqrt 2), -(lam / Real.sqrt 2);
     -1 + lam, 0, lam / Real.sqrt 2, -(lam / Real.sqrt 2);
     lam / Real.sqrt 2, -(lam / Real.sqrt 2), 0, 1 - lam;
     lam / Real.sqrt 2, lam / Real.sqrt 2, -1 + lam, 0]

/-- The `6 × 6` real fiducial covariance matrix `Γ(lam) = [[X, Y], [-Yᵀ, Z]]`.
Source: arXiv:2011.12127, lines 2542, 2557–2573; arXiv:1405.0447, lines 177, 282–297. -/
noncomputable def chiralFiducialCov (lam : ℝ) : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ :=
  Matrix.fromBlocks (chiralX lam) (chiralY lam) (-(chiralY lam)ᵀ) (chiralZ lam)

/-- Skew-symmetry of `chiralFiducialCov lam` for all `lam : ℝ`.
Source: arXiv:2011.12127, lines 2540–2542, 2557–2571. -/
theorem chiralFiducialCov_transpose (lam : ℝ) :
    (chiralFiducialCov lam)ᵀ = -chiralFiducialCov lam := by
  simp only [chiralFiducialCov, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
    Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg]
  congr 1
  · ext i j; fin_cases i <;> fin_cases j <;> simp [chiralX] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [chiralZ] <;> ring

private lemma chiralFiducial_sq_poly {lam s r : ℝ} (hs2 : s ^ 2 = lam - lam ^ 2)
    (hr2 : r ^ 2 = 2) :
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 - 2 * lam; -1 + 2 * lam, 0]
    let Y : Matrix (Fin 2) (Fin 4) ℝ := !![s, -s, 0, -(s * r); -s, -s, -(s * r), 0]
    let Z : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, 1 - lam, -(lam * r / 2), -(lam * r / 2); -1 + lam, 0, lam * r / 2, -(lam * r / 2);
         lam * r / 2, -(lam * r / 2), 0, 1 - lam; lam * r / 2, lam * r / 2, -1 + lam, 0]
    (Matrix.fromBlocks X Y (-Yᵀ) Z) ^ 2 = -1 := by
  intro X Y Z
  have hneg1 : (-1 : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ) =
      Matrix.fromBlocks (-1) 0 0 (-1) := by
    simp only [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, neg_zero]
  rw [sq, Matrix.fromBlocks_multiply, hneg1]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [X, Y, Z, Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply,
      Matrix.transpose_apply, Matrix.one_apply, Matrix.zero_apply, Fin.sum_univ_two,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceEq, ite_true, ite_false]
  · linear_combination (-s^2) * hr2 + (-4) * hs2
  · ring
  · ring
  · linear_combination (-s^2) * hr2 + (-4) * hs2
  · linear_combination (-lam * s / 2) * hr2
  · linear_combination (-lam * s / 2) * hr2
  · ring
  · ring
  · linear_combination (-lam * s / 2) * hr2
  · linear_combination (lam * s / 2) * hr2
  · ring
  · ring
  · linear_combination (-lam * s / 2) * hr2
  · linear_combination (-lam * s / 2) * hr2
  · linear_combination (-lam * s / 2) * hr2
  · linear_combination (lam * s / 2) * hr2
  · ring
  · ring
  · ring
  · ring
  · linear_combination (-lam^2 / 2) * hr2 + (-2) * hs2
  · ring
  · linear_combination (-r) * hs2
  · linear_combination (r) * hs2
  · ring
  · linear_combination (-lam^2 / 2) * hr2 + (-2) * hs2
  · linear_combination (-r) * hs2
  · linear_combination (-r) * hs2
  · linear_combination (-r) * hs2
  · linear_combination (-r) * hs2
  · linear_combination (-lam^2/2 - s^2) * hr2 + (-2) * hs2
  · ring
  · linear_combination (r) * hs2
  · linear_combination (-r) * hs2
  · ring
  · linear_combination (-lam^2/2 - s^2) * hr2 + (-2) * hs2

/-- For every `lam ∈ [0, 1]`, `(chiralFiducialCov lam)² = -1`.
Source: arXiv:2011.12127, lines 2544, 2557–2573; arXiv:1405.0447, lines 179, 267, 282–297. -/
theorem chiralFiducialCov_sq {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (chiralFiducialCov lam) ^ 2 = -1 := by
  have hs2 : Real.sqrt (lam - lam ^ 2) ^ 2 = lam - lam ^ 2 := Real.sq_sqrt (by nlinarith)
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiv : lam / Real.sqrt 2 = lam * Real.sqrt 2 / 2 := by
    have hr2_ne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hr2_ne]; rw [hr2]
  have hY : chiralY lam = !![Real.sqrt (lam - lam ^ 2), -Real.sqrt (lam - lam ^ 2), 0,
      -(Real.sqrt (lam - lam ^ 2) * Real.sqrt 2); -Real.sqrt (lam - lam ^ 2),
      -Real.sqrt (lam - lam ^ 2), -(Real.sqrt (lam - lam ^ 2) * Real.sqrt 2), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [chiralY]
  have hZ : chiralZ lam =
      !![0, 1 - lam, -(lam * Real.sqrt 2 / 2), -(lam * Real.sqrt 2 / 2);
         -1 + lam, 0, lam * Real.sqrt 2 / 2, -(lam * Real.sqrt 2 / 2);
         lam * Real.sqrt 2 / 2, -(lam * Real.sqrt 2 / 2), 0, 1 - lam;
         lam * Real.sqrt 2 / 2, lam * Real.sqrt 2 / 2, -1 + lam, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [chiralZ, hdiv]
  rw [chiralFiducialCov, chiralX, hY, hZ]; exact chiralFiducial_sq_poly hs2 hr2

/-- For every `lam ∈ [0, 1]`, `chiralFiducialCov lam` is a pure real fermionic covariance matrix.
Source: arXiv:2011.12127, lines 2544, 2557–2573. -/
theorem chiralFiducialCov_isPure {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsPureFermionicCovariance (chiralFiducialCov lam) :=
  ⟨chiralFiducialCov_transpose lam, chiralFiducialCov_sq h0 h1⟩

/-- Anti-Hermitian inverse momentum-space bond covariance `ω(k) = G_ω(k)⁻¹ = -G_ω(k)` entering
`Z + ω(k)`. Source: arXiv:1405.0447, lines 198–208, 781, 1030–1033; cf. arXiv:2011.12127,
lines 2548–2549 (which omits the off-diagonal minus sign). -/
noncomputable def chiralBondCov (kx ky : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -Complex.exp (kx * Complex.I), 0, 0;
     Complex.exp (-(kx * Complex.I)), 0, 0, 0;
     0, 0, 0, -Complex.exp (ky * Complex.I);
     0, 0, Complex.exp (-(ky * Complex.I)), 0]

private lemma bondCov_template_sq {R : Type*} [CommRing R] {a a' b b' : R}
    (ha : a * a' = 1) (hb : b * b' = 1) :
    (!![0, -a, 0, 0; a', 0, 0, 0; 0, 0, 0, -b; 0, 0, b', 0] : Matrix (Fin 4) (Fin 4) R) ^ 2 =
      -1 := by
  have ha' : a' * a = 1 := by rw [mul_comm, ha]
  have hb' : b' * b = 1 := by rw [mul_comm, hb]
  rw [sq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.neg_apply, Matrix.one_apply, Fin.reduceEq,
      ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, neg_mul, mul_neg, neg_zero,
      ha, hb, ha', hb']

/-- `chiralBondCov kx ky` is a pure momentum-space covariance matrix (`ωᴴ = -ω`, `ω² = -1`).
Source: arXiv:1405.0447, lines 202–208, 786, 1030–1033. -/
theorem chiralBondCov_isPure (kx ky : ℝ) : IsPureMomentumCovariance (chiralBondCov kx ky) := by
  have h1 : ∀ θ : ℝ, star (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) :=
    fun θ => by rw [Complex.star_def, ← Complex.exp_conj]; simp
  have h2 : ∀ θ : ℝ, star (Complex.exp (-(θ * Complex.I))) = Complex.exp (θ * Complex.I) :=
    fun θ => by rw [Complex.star_def, ← Complex.exp_conj]; simp
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [chiralBondCov, h1, h2]
  · exact bondCov_template_sq (by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero])
      (by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero])

/-! ### Exact determinant and invertibility locus of `Z(lam) + ω(k)` -/

/-- The `4 × 4` virtual contraction matrix `M(lam, k) = Z(lam) + ω(k) = Z(lam) - G_ω(k)`.
Source: arXiv:2011.12127, line 2546; arXiv:1405.0447, line 198. -/
noncomputable def chiralVirtualMatrix (lam kx ky : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (chiralZ lam).map Complex.ofReal + chiralBondCov kx ky

/-- Closed-form real determinant of `Z(lam) + ω(k)`:
`4(1 - lam)²(1 - cos kx)(1 - cos ky) + 2 lam²(1 - cos kx cos ky)`.
Source: arXiv:1405.0447, lines 209, 336–338. -/
noncomputable def chiralDetReal (lam kx ky : ℝ) : ℝ :=
  4 * (1 - lam) ^ 2 * (1 - Real.cos kx) * (1 - Real.cos ky) +
    2 * lam ^ 2 * (1 - Real.cos kx * Real.cos ky)

private lemma cos_ofReal_eq_exp (θ : ℝ) :
    (Real.cos θ : ℂ) =
      (Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos, ← Complex.exp_neg, neg_mul]

private lemma I_mul_sin_ofReal_eq_exp (θ : ℝ) :
    Complex.I * (Real.sin θ : ℂ) =
      (Complex.exp (θ * Complex.I) - (Complex.exp (θ * Complex.I))⁻¹) / 2 := by
  rw [Complex.ofReal_sin, Complex.sin, ← Complex.exp_neg, neg_mul]
  calc Complex.I * ((Complex.exp (-(θ * Complex.I)) - Complex.exp (θ * Complex.I)) *
          Complex.I / 2)
      = Complex.I ^ 2 * (Complex.exp (-(θ * Complex.I)) - Complex.exp (θ * Complex.I)) / 2 := by
        ring
    _ = (Complex.exp (θ * Complex.I) - Complex.exp (-(θ * Complex.I))) / 2 := by
        rw [Complex.I_sq]; ring

private lemma det_chiralVirtual_template {R : Type*} [CommRing R] (a ac b bc c : R) :
    (!![0, a, -c, -c; ac, 0, c, -c; c, -c, 0, b; c, c, bc, 0] : Matrix (Fin 4) (Fin 4) R).det =
      a * ac * b * bc - c ^ 2 * (a - ac) * (b - bc) + 4 * c ^ 4 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_castSucc]
  norm_num [Fin.succ]; ring

private lemma chiral_lam_div_sqrt_two (lam : ℝ) :
    ((lam / Real.sqrt 2 : ℝ) : ℂ) = (lam : ℂ) * (Real.sqrt 2 : ℂ) / 2 := by
  have hr2 : lam / Real.sqrt 2 = lam * Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff (Real.sqrt_ne_zero'.mpr two_pos) two_ne_zero, mul_assoc,
      Real.mul_self_sqrt two_pos.le]
  rw [hr2, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]

private lemma chiralVirtualMatrix_eq (lam kx ky : ℝ) :
    chiralVirtualMatrix lam kx ky =
      !![0, 1 - (lam : ℂ) - Complex.exp (kx * Complex.I),
          -((lam : ℂ) * (Real.sqrt 2 : ℂ) / 2), -((lam : ℂ) * (Real.sqrt 2 : ℂ) / 2);
         -1 + (lam : ℂ) + (Complex.exp (kx * Complex.I))⁻¹, 0,
          (lam : ℂ) * (Real.sqrt 2 : ℂ) / 2, -((lam : ℂ) * (Real.sqrt 2 : ℂ) / 2);
         (lam : ℂ) * (Real.sqrt 2 : ℂ) / 2, -((lam : ℂ) * (Real.sqrt 2 : ℂ) / 2), 0,
          1 - (lam : ℂ) - Complex.exp (ky * Complex.I);
         (lam : ℂ) * (Real.sqrt 2 : ℂ) / 2, (lam : ℂ) * (Real.sqrt 2 : ℂ) / 2,
          -1 + (lam : ℂ) + (Complex.exp (ky * Complex.I))⁻¹, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [chiralVirtualMatrix, chiralZ, chiralBondCov, Matrix.add_apply, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one,
      chiral_lam_div_sqrt_two, Complex.exp_neg, add_zero, sub_eq_add_neg]

/-- Exact closed-form determinant of `Z(lam) + ω(k)`.
Source: arXiv:2011.12127, line 2553; arXiv:1405.0447, lines 209, 336–338. -/
theorem det_chiralVirtualMatrix (lam kx ky : ℝ) :
    (chiralVirtualMatrix lam kx ky).det = (chiralDetReal lam kx ky : ℂ) := by
  rw [chiralVirtualMatrix_eq, det_chiralVirtual_template]
  have hr2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  set c : ℂ := (lam : ℂ) * (Real.sqrt 2 : ℂ) / 2 with hc
  have hc2 : c ^ 2 = (lam : ℂ) ^ 2 / 2 := by rw [hc]; linear_combination (lam : ℂ) ^ 2 / 4 * hr2
  have hprod (θ : ℝ) : (1 - (lam : ℂ) - Complex.exp (θ * Complex.I)) *
      (-1 + (lam : ℂ) + (Complex.exp (θ * Complex.I))⁻¹) =
      -((1 - (lam : ℂ)) ^ 2 - 2 * (1 - (lam : ℂ)) * (Real.cos θ : ℂ) + 1) := by
    rw [cos_ofReal_eq_exp]
    linear_combination -mul_inv_cancel₀ (Complex.exp_ne_zero (θ * Complex.I))
  have hdiff (θ : ℝ) : (1 - (lam : ℂ) - Complex.exp (θ * Complex.I)) -
      (-1 + (lam : ℂ) + (Complex.exp (θ * Complex.I))⁻¹) =
      2 * (1 - (lam : ℂ) - (Real.cos θ : ℂ)) := by
    rw [cos_ofReal_eq_exp]; ring
  rw [mul_assoc (_ * _), hprod kx, hprod ky, hdiff kx, hdiff ky, hc2,
    show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]
  simp only [chiralDetReal, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]; ring

/-- `chiralDetReal lam kx ky ≥ 0` everywhere. Source: arXiv:1405.0447, lines 336–340. -/
theorem chiralDetReal_nonneg (lam kx ky : ℝ) : 0 ≤ chiralDetReal lam kx ky := by
  have hcx : 0 ≤ 1 - Real.cos kx := sub_nonneg.mpr (Real.cos_le_one kx)
  have hcy : 0 ≤ 1 - Real.cos ky := sub_nonneg.mpr (Real.cos_le_one ky)
  have hcxy : 0 ≤ 1 - Real.cos kx * Real.cos ky := by
    nlinarith [Real.neg_one_le_cos kx, Real.cos_le_one kx,
      Real.neg_one_le_cos ky, Real.cos_le_one ky]
  unfold chiralDetReal; positivity

/-- For `lam ∈ (0, 1)`, `chiralDetReal lam kx ky = 0 ↔ cos kx = 1 ∧ cos ky = 1`.
Source: arXiv:1405.0447, lines 336–340. -/
theorem chiralDetReal_eq_zero_iff {lam kx ky : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    chiralDetReal lam kx ky = 0 ↔ Real.cos kx = 1 ∧ Real.cos ky = 1 := by
  refine ⟨fun hdet => ?_, fun ⟨hkx, hky⟩ => by simp [chiralDetReal, hkx, hky]⟩
  have hcx : 0 ≤ 1 - Real.cos kx := sub_nonneg.mpr (Real.cos_le_one kx)
  have hcy : 0 ≤ 1 - Real.cos ky := sub_nonneg.mpr (Real.cos_le_one ky)
  have hcxy : 0 ≤ 1 - Real.cos kx * Real.cos ky := by
    nlinarith [Real.neg_one_le_cos kx, Real.cos_le_one kx,
      Real.neg_one_le_cos ky, Real.cos_le_one ky]
  have hP0 : 4 * (1 - lam) ^ 2 * (1 - Real.cos kx) * (1 - Real.cos ky) = 0 := by
    unfold chiralDetReal at hdet
    have : 0 ≤ 4 * (1 - lam) ^ 2 * (1 - Real.cos kx) * (1 - Real.cos ky) := by positivity
    have : 0 ≤ 2 * lam ^ 2 * (1 - Real.cos kx * Real.cos ky) := by positivity
    linarith
  have hQ0 : 2 * lam ^ 2 * (1 - Real.cos kx * Real.cos ky) = 0 := by
    unfold chiralDetReal at hdet; linarith
  have hcc : Real.cos kx * Real.cos ky = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hQ0).resolve_left (by positivity))).symm
  have hprod : (1 - Real.cos kx) * (1 - Real.cos ky) = 0 := by
    rw [mul_assoc] at hP0
    exact (mul_eq_zero.mp hP0).resolve_left (by have := sub_pos.mpr h1; positivity)
  rcases mul_eq_zero.mp hprod with h | h
  · have hkx : Real.cos kx = 1 := by linarith
    exact ⟨hkx, by simpa [hkx] using hcc⟩
  · have hky : Real.cos ky = 1 := by linarith
    exact ⟨by simpa [hky] using hcc, hky⟩

/-- For `lam ∈ (0, 1)`, `Z(lam) + ω(k)` is invertible iff `(kx, ky) ∉ (2πℤ)²`.
Source: arXiv:1405.0447, lines 209, 340. -/
theorem chiralVirtualMatrix_isUnit_det_iff {lam kx ky : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    IsUnit (chiralVirtualMatrix lam kx ky).det ↔ ¬ (Real.cos kx = 1 ∧ Real.cos ky = 1) := by
  rw [det_chiralVirtualMatrix, isUnit_iff_ne_zero, Complex.ofReal_ne_zero,
    not_iff_not, chiralDetReal_eq_zero_iff h0 h1]

/-! ### Closed-form momentum-space physical covariance and Bloch sphere -/

/-- Momentum-space physical covariance `G(k) = X(lam) + Y(lam) (Z(lam) + ω(k))⁻¹ Y(lam)ᵀ`.
Source: arXiv:2011.12127, line 2546; arXiv:1405.0447, line 198. -/
noncomputable def chiralPhysicalCov (lam kx ky : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  gaussianSchur ((chiralX lam).map Complex.ofReal) ((chiralY lam).map Complex.ofReal)
    ((chiralZ lam).map Complex.ofReal) (chiralBondCov kx ky)

/-- Bloch-vector covariance matrix `[[i d_x, d_z + i d_y], [-d_z + i d_y, -i d_x]]`.
Source: arXiv:1405.0447, lines 189–193 (`eq:G-param`). -/
def blochCovarianceMatrix (dx dy dz : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * dx, dz + Complex.I * dy; -dz + Complex.I * dy, -(Complex.I * dx)]

private lemma inv_smul_blochCovarianceMatrix (d dx dy dz : ℝ) :
    (d : ℂ)⁻¹ • blochCovarianceMatrix dx dy dz =
      blochCovarianceMatrix (dx / d) (dy / d) (dz / d) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [blochCovarianceMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Complex.ofReal_div] <;> ring

/-- First Bloch component `d_x(lam, k)`. Source: arXiv:1405.0447, line 336. -/
noncomputable def chiralBlochDx (lam kx ky : ℝ) : ℝ :=
  -(4 * lam * (1 - lam) * Real.sin kx * (1 - Real.cos ky)) / chiralDetReal lam kx ky

/-- Second Bloch component `d_y(lam, k)`. Source: arXiv:1405.0447, line 337. -/
noncomputable def chiralBlochDy (lam kx ky : ℝ) : ℝ :=
  (4 * lam * (1 - lam) * Real.sin ky * (1 - Real.cos kx)) / chiralDetReal lam kx ky

/-- Third Bloch component `d_z(lam, k)`, continuously extended by `-1` at `(2πℤ)²`.
Source: arXiv:1405.0447, lines 330, 338. -/
noncomputable def chiralBlochDz (lam kx ky : ℝ) : ℝ :=
  if chiralDetReal lam kx ky = 0 then -1
  else (4 * (1 - lam) ^ 2 * (1 - Real.cos kx) * (1 - Real.cos ky) -
    2 * lam ^ 2 * (1 - Real.cos kx * Real.cos ky)) / chiralDetReal lam kx ky

private noncomputable def chiralDetPoly (lam zx zy : ℂ) : ℂ :=
  4 * (1 - lam) ^ 2 * (1 - (zx + zx⁻¹) / 2) * (1 - (zy + zy⁻¹) / 2) +
    2 * lam ^ 2 * (1 - (zx + zx⁻¹) / 2 * ((zy + zy⁻¹) / 2))

private noncomputable def chiralWitnessPoly (lam r zx zy : ℂ) : Matrix (Fin 2) (Fin 4) ℂ :=
  !![(1 - lam) * zy⁻¹ - (2 - 3 * lam) + (1 - 2 * lam) * zy -
       zx⁻¹ * (zy⁻¹ - (2 - lam) + (1 - lam) * zy),
     (1 - lam) * zy⁻¹ - (2 - 3 * lam) + (1 - 2 * lam) * zy -
       zx * (zy⁻¹ - (2 - lam) + (1 - lam) * zy),
     (2 - zx - zx⁻¹) * ((2 - lam) * zy⁻¹ - (2 - 3 * lam)) * r / 2,
     lam * (zx - zx⁻¹) * (1 - zy) * r / 2;
     (1 - lam) * zy - (2 - 3 * lam) + (1 - 2 * lam) * zy⁻¹ -
       zx⁻¹ * (zy - (2 - lam) + (1 - lam) * zy⁻¹),
     -((1 - lam) * zy - (2 - 3 * lam) + (1 - 2 * lam) * zy⁻¹) +
       zx * (zy - (2 - lam) + (1 - lam) * zy⁻¹),
     -(lam * (zx - zx⁻¹) * (1 - zy⁻¹) * r / 2),
     (2 - zx - zx⁻¹) * ((2 - 3 * lam) - (2 - lam) * zy) * r / 2]

private noncomputable def chiralYBase : Matrix (Fin 2) (Fin 4) ℂ :=
  !![1, -1, 0, -(Real.sqrt 2 : ℂ); -1, -1, -(Real.sqrt 2 : ℂ), 0]

private lemma chiralDetReal_cast_eq_poly (lam kx ky : ℝ) :
    (chiralDetReal lam kx ky : ℂ) =
      chiralDetPoly lam (Complex.exp (kx * Complex.I)) (Complex.exp (ky * Complex.I)) := by
  simp only [chiralDetReal, chiralDetPoly, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat,
    cos_ofReal_eq_exp]

private lemma chiralWitnessPoly_mul_virtual {lam r zx zy : ℂ}
    (hr : r ^ 2 = 2) (hzx : zx ≠ 0) (hzy : zy ≠ 0) :
    chiralWitnessPoly lam r zx zy *
        !![0, 1 - lam - zx, -(lam * r / 2), -(lam * r / 2);
           -1 + lam + zx⁻¹, 0, lam * r / 2, -(lam * r / 2);
           lam * r / 2, -(lam * r / 2), 0, 1 - lam - zy;
           lam * r / 2, lam * r / 2, -1 + lam + zy⁻¹, 0] =
      chiralDetPoly lam zx zy • !![1, -1, 0, -r; -1, -1, -r, 0] := by
  have hx := mul_inv_cancel₀ hzx
  have hy := mul_inv_cancel₀ hzy
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [chiralWitnessPoly, chiralDetPoly, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk]
  · linear_combination (lam * zy - lam - zy - zy⁻¹ + 2) * hx + (-lam * (lam * zx * zy - lam * zx *
      zy⁻¹ + 2 * lam * zx - lam * zx⁻¹ * zy - lam * zx⁻¹ * zy⁻¹ + 4 * lam * zx⁻¹ + 2 * lam * zy⁻¹
      - 6 * lam + 2 * zx * zy⁻¹ - 2 * zx + 2 * zx⁻¹ * zy⁻¹ - 2 * zx⁻¹ - 4 * zy⁻¹ + 4) / 4) * hr
  · linear_combination (-lam * zy + lam + zy + zy⁻¹ - 2) * hx + (-lam * (lam * zx * zy + lam * zx
      * zy⁻¹ - 4 * lam * zx - lam * zx⁻¹ * zy + lam * zx⁻¹ * zy⁻¹ - 2 * lam * zx⁻¹ - 2 * lam *
      zy⁻¹ + 6 * lam - 2 * zx * zy⁻¹ + 2 * zx - 2 * zx⁻¹ * zy⁻¹ + 2 * zx⁻¹ + 4 * zy⁻¹ - 4) / 4) * hr
  · linear_combination (-lam * r * (zx - zx⁻¹) / 2) * hy
  · linear_combination (-r * (lam - 2) * (zx + zx⁻¹ - 2) / 2) * hy
  · linear_combination (-lam * zy⁻¹ + lam + zy + zy⁻¹ - 2) * hx + (-lam * (lam * zx * zy - lam *
      zx * zy⁻¹ - 2 * lam * zx + lam * zx⁻¹ * zy + lam * zx⁻¹ * zy⁻¹ - 4 * lam * zx⁻¹ - 2 * lam *
      zy + 6 * lam - 2 * zx * zy + 2 * zx - 2 * zx⁻¹ * zy + 2 * zx⁻¹ + 4 * zy - 4) / 4) * hr
  · linear_combination (-lam * zy⁻¹ + lam + zy + zy⁻¹ - 2) * hx + (-lam * (lam * zx * zy + lam *
      zx * zy⁻¹ - 4 * lam * zx + lam * zx⁻¹ * zy - lam * zx⁻¹ * zy⁻¹ - 2 * lam * zx⁻¹ - 2 * lam *
      zy + 6 * lam - 2 * zx * zy + 2 * zx - 2 * zx⁻¹ * zy + 2 * zx⁻¹ + 4 * zy - 4) / 4) * hr
  · linear_combination (-r * (lam - 2) * (zx + zx⁻¹ - 2) / 2) * hy
  · linear_combination (-lam * r * (zx - zx⁻¹) / 2) * hy

private lemma chiralWitnessPoly_mul_YBase_transpose {lam r zx zy : ℂ} (hr : r ^ 2 = 2) :
    let cx := (zx + zx⁻¹) / 2
    let cy := (zy + zy⁻¹) / 2
    let dz := 4 * (1 - lam) ^ 2 * (1 - cx) * (1 - cy) - 2 * lam ^ 2 * (1 - cx * cy)
    let dx := -(4 * lam * (1 - lam) * ((zx - zx⁻¹) / 2) * (1 - cy))
    let dy := 4 * lam * (1 - lam) * ((zy - zy⁻¹) / 2) * (1 - cx)
    chiralDetPoly lam zx zy • !![0, 1 - 2 * lam; -1 + 2 * lam, 0] +
      (lam - lam ^ 2) • (chiralWitnessPoly lam r zx zy * !![1, -1, 0, -r; -1, -1, -r, 0]ᵀ) =
    !![dx, dz + dy; -dz + dy, -dx] := by
  intro cx cy dz dx dy
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [chiralWitnessPoly, chiralDetPoly, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Matrix.add_apply, Matrix.transpose_apply, cx, cy, dz, dx, dy]
  · linear_combination (-lam^2 * (lam - 1) * (zx - zx⁻¹) * (zy - 1) / 2) * hr
  · linear_combination (lam * (lam - 1) * (zx + zx⁻¹ - 2) * (lam * zy⁻¹ - 3 * lam - 2 * zy⁻¹ +
      2) / 2) * hr
  · linear_combination (-lam * (lam - 1) * (zx + zx⁻¹ - 2) * (lam * zy - 3 * lam - 2 * zy + 2) / 2)
      * hr
  · linear_combination (lam^2 * (lam - 1) * (zx - zx⁻¹) * (zy⁻¹ - 1) / 2) * hr

/-- Exact closed-form Bloch-sphere representation of `chiralPhysicalCov lam kx ky` away from
`(2πℤ)²`. Source: arXiv:2011.12127, lines 2546, 2555–2573; arXiv:1405.0447, lines 189–209,
335–339. -/
theorem chiralPhysicalCov_eq_bloch {lam kx ky : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hk : ¬ (Real.cos kx = 1 ∧ Real.cos ky = 1)) :
    chiralPhysicalCov lam kx ky =
      blochCovarianceMatrix (chiralBlochDx lam kx ky) (chiralBlochDy lam kx ky)
        (chiralBlochDz lam kx ky) := by
  have hdet_ne : chiralDetReal lam kx ky ≠ 0 := by
    rwa [ne_eq, chiralDetReal_eq_zero_iff h0 h1]
  have hdetC_ne : (chiralDetReal lam kx ky : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdet_ne
  have hr2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  set U := chiralWitnessPoly lam (Real.sqrt 2)
    (Complex.exp (kx * Complex.I)) (Complex.exp (ky * Complex.I))
  have hUM : U * chiralVirtualMatrix lam kx ky =
      (chiralDetReal lam kx ky : ℂ) • chiralYBase := by
    rw [chiralVirtualMatrix_eq, chiralDetReal_cast_eq_poly]
    exact chiralWitnessPoly_mul_virtual hr2 (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hU_inv : chiralYBase * (chiralVirtualMatrix lam kx ky)⁻¹ =
      (chiralDetReal lam kx ky : ℂ)⁻¹ • U := by
    have hmul := congrArg (fun X => X * (chiralVirtualMatrix lam kx ky)⁻¹) hUM
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      ((chiralVirtualMatrix_isUnit_det_iff h0 h1).mpr hk), Matrix.mul_one, Matrix.smul_mul] at hmul
    simpa only [smul_smul, inv_mul_cancel₀ hdetC_ne, one_smul] using
      congrArg (fun X => (chiralDetReal lam kx ky : ℂ)⁻¹ • X) hmul.symm
  have hY_eq : (chiralY lam).map Complex.ofReal =
      (Real.sqrt (lam - lam ^ 2) : ℂ) • chiralYBase := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [chiralY, chiralYBase]
  have hY_conj : ((chiralY lam).map Complex.ofReal)ᴴ =
      (Real.sqrt (lam - lam ^ 2) : ℂ) • chiralYBaseᵀ := by
    rw [← Matrix.transpose_smul, ← hY_eq]
    ext i j
    exact Complex.conj_ofReal _
  have hs2 : (Real.sqrt (lam - lam ^ 2) : ℂ) * (Real.sqrt (lam - lam ^ 2) : ℂ) =
      ((lam - lam ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt]
    rw [show lam - lam ^ 2 = lam * (1 - lam) by ring]
    exact mul_nonneg h0.le (sub_nonneg.mpr h1.le)
  have hnum : (chiralDetReal lam kx ky : ℂ) • (chiralX lam).map Complex.ofReal +
      ((lam - lam ^ 2 : ℝ) : ℂ) • (U * chiralYBaseᵀ) =
      blochCovarianceMatrix (-(4 * lam * (1 - lam) * Real.sin kx * (1 - Real.cos ky)))
        (4 * lam * (1 - lam) * Real.sin ky * (1 - Real.cos kx))
        (4 * (1 - lam) ^ 2 * (1 - Real.cos kx) * (1 - Real.cos ky) -
          2 * lam ^ 2 * (1 - Real.cos kx * Real.cos ky)) := by
    have hX : (chiralX lam).map Complex.ofReal =
        !![0, 1 - 2 * (lam : ℂ); -1 + 2 * (lam : ℂ), 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [chiralX]
    rw [chiralYBase, hX, chiralDetReal_cast_eq_poly, Complex.ofReal_sub, Complex.ofReal_pow,
      chiralWitnessPoly_mul_YBase_transpose hr2]
    have hIsx := I_mul_sin_ofReal_eq_exp kx
    have hIsy := I_mul_sin_ofReal_eq_exp ky
    ext i j; fin_cases i <;> fin_cases j <;>
      (dsimp [blochCovarianceMatrix];
       simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
         Complex.ofReal_one, Complex.ofReal_ofNat, cos_ofReal_eq_exp, ← hIsx, ← hIsy];
       ring)
  have hschur : chiralPhysicalCov lam kx ky = (chiralDetReal lam kx ky : ℂ)⁻¹ •
      ((chiralDetReal lam kx ky : ℂ) • (chiralX lam).map Complex.ofReal +
        ((lam - lam ^ 2 : ℝ) : ℂ) • (U * chiralYBaseᵀ)) := by
    unfold chiralPhysicalCov gaussianSchur
    change (chiralX lam).map Complex.ofReal + (chiralY lam).map Complex.ofReal *
      (chiralVirtualMatrix lam kx ky)⁻¹ * ((chiralY lam).map Complex.ofReal)ᴴ = _
    rw [hY_conj, hY_eq, Matrix.smul_mul, hU_inv, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.smul_mul, smul_smul, hs2, smul_add, smul_smul,
      inv_mul_cancel₀ hdetC_ne, one_smul, smul_smul, mul_comm]
  rw [hschur, hnum, inv_smul_blochCovarianceMatrix, chiralBlochDx, chiralBlochDy,
    chiralBlochDz, ite_eq_right hdet_ne]

/-- Away from `(2πℤ)²`, `chiralPhysicalCov lam kx ky` is pure and anti-Hermitian.
Source: arXiv:2011.12127, lines 2544–2552; arXiv:1405.0447, line 188. -/
theorem chiralPhysicalCov_isPure {lam kx ky : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hk : ¬ (Real.cos kx = 1 ∧ Real.cos ky = 1)) :
    IsPureMomentumCovariance (chiralPhysicalCov lam kx ky) := by
  have hΓR := chiralFiducialCov_isPure h0.le h1.le
  have hY_conj : -((chiralY lam).map Complex.ofReal)ᴴ =
      (-(chiralY lam)ᵀ).map Complex.ofReal := by ext i j; simp
  have hΓC : IsPureMomentumCovariance
      (Matrix.fromBlocks ((chiralX lam).map Complex.ofReal) ((chiralY lam).map Complex.ofReal)
        (-((chiralY lam).map Complex.ofReal)ᴴ) ((chiralZ lam).map Complex.ofReal)) := by
    rw [hY_conj, ← Matrix.fromBlocks_map]
    refine ⟨?_, ?_⟩
    · ext i j
      have hT := congrFun (congrFun hΓR.1 i) j
      simp only [chiralFiducialCov, Matrix.conjTranspose_apply, Matrix.transpose_apply,
        Matrix.map_apply, Matrix.neg_apply, Complex.star_def, Complex.conj_ofReal] at hT ⊢
      exact_mod_cast hT
    · change (Complex.ofRealHom.mapMatrix (chiralFiducialCov lam)) ^ 2 = -1
      rw [← map_pow, hΓR.2, map_neg, map_one]
  exact gaussianSchur_isPureMomentumCovariance hΓC (chiralBondCov_isPure kx ky)
    ((chiralVirtualMatrix_isUnit_det_iff h0 h1).mpr hk)

/-- The Bloch vector `(d_x, d_y, d_z)` lies on `S²` at every `(kx, ky) ∈ ℝ²`.
Source: arXiv:1405.0447, line 195 (`|d̂(k)| = 1`). -/
theorem chiralBloch_norm_sq {lam : ℝ} (kx ky : ℝ) :
    chiralBlochDx lam kx ky ^ 2 + chiralBlochDy lam kx ky ^ 2 +
      chiralBlochDz lam kx ky ^ 2 = 1 := by
  by_cases hdet : chiralDetReal lam kx ky = 0
  · simp [chiralBlochDx, chiralBlochDy, chiralBlochDz, hdet]
  · simp only [chiralBlochDx, chiralBlochDy, chiralBlochDz, hdet, ↓reduceIte]
    field_simp [hdet]; unfold chiralDetReal; rw [Real.sin_sq, Real.sin_sq]; ring

/-- At `lam = 1/2`, the Bloch vector agrees verbatim with `eq:dx`, `eq:dy`, `eq:dz` of
Wahl–Haßler–Tu–Cirac–Schuch 2014 (arXiv:1405.0447, lines 336–338). -/
theorem chiralBloch_half_eq {kx ky : ℝ} (hk : ¬ (Real.cos kx = 1 ∧ Real.cos ky = 1)) :
    let D := 3 - 2 * Real.cos kx - 2 * Real.cos ky + Real.cos kx * Real.cos ky
    chiralBlochDx (1 / 2) kx ky = -(2 * Real.sin kx * (1 - Real.cos ky)) / D ∧
    chiralBlochDy (1 / 2) kx ky = (2 * Real.sin ky * (1 - Real.cos kx)) / D ∧
    chiralBlochDz (1 / 2) kx ky =
      (1 - 2 * Real.cos kx - 2 * Real.cos ky + 3 * Real.cos kx * Real.cos ky) / D := by
  have hdet_ne : chiralDetReal (1 / 2) kx ky ≠ 0 := by
    rwa [ne_eq, chiralDetReal_eq_zero_iff (by norm_num) (by norm_num)]
  have hD : chiralDetReal (1 / 2) kx ky =
      (3 - 2 * Real.cos kx - 2 * Real.cos ky + Real.cos kx * Real.cos ky) / 2 := by
    unfold chiralDetReal; ring
  have hD_ne : 3 - 2 * Real.cos kx - 2 * Real.cos ky + Real.cos kx * Real.cos ky ≠ 0 := by
    intro h; apply hdet_ne; rw [hD, h, zero_div]
  refine ⟨?_, ?_, ?_⟩
  · rw [chiralBlochDx, hD]; field_simp [hD_ne]; ring
  · rw [chiralBlochDy, hD]; field_simp [hD_ne]; ring
  · simp only [chiralBlochDz, hdet_ne, ↓reduceIte]; rw [hD]; field_simp [hD_ne]; ring

/-! ### Topological sign flip at the four time-reversal-invariant momenta -/

/-- Exact Bloch vectors at `(0, 0)`, `(π, 0)`, `(0, π)`, and `(π, π)`: `d_z` equals `-1` at the
first three and flips to `+1` at `(π, π)`. -/
theorem chiralBloch_at_trims {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    (chiralBlochDx lam 0 0 = 0 ∧ chiralBlochDy lam 0 0 = 0 ∧ chiralBlochDz lam 0 0 = -1) ∧
    (chiralBlochDx lam Real.pi 0 = 0 ∧ chiralBlochDy lam Real.pi 0 = 0 ∧
      chiralBlochDz lam Real.pi 0 = -1) ∧
    (chiralBlochDx lam 0 Real.pi = 0 ∧ chiralBlochDy lam 0 Real.pi = 0 ∧
      chiralBlochDz lam 0 Real.pi = -1) ∧
    (chiralBlochDx lam Real.pi Real.pi = 0 ∧ chiralBlochDy lam Real.pi Real.pi = 0 ∧
      chiralBlochDz lam Real.pi Real.pi = 1) := by
  have hd00 : chiralDetReal lam 0 0 = 0 := by simp [chiralDetReal]
  have hdP0 : chiralDetReal lam Real.pi 0 = 4 * lam ^ 2 := by simp [chiralDetReal]; ring
  have hd0P : chiralDetReal lam 0 Real.pi = 4 * lam ^ 2 := by simp [chiralDetReal]; ring
  have hdPP : chiralDetReal lam Real.pi Real.pi = 16 * (1 - lam) ^ 2 := by
    simp [chiralDetReal]; ring
  have hP0_ne : chiralDetReal lam Real.pi 0 ≠ 0 := by rw [hdP0]; positivity
  have h0P_ne : chiralDetReal lam 0 Real.pi ≠ 0 := by rw [hd0P]; positivity
  have hPP_ne : chiralDetReal lam Real.pi Real.pi ≠ 0 := by rw [hdPP]; positivity
  refine ⟨by simp [chiralBlochDx, chiralBlochDy, chiralBlochDz, hd00],
    ⟨by simp [chiralBlochDx], by simp [chiralBlochDy], ?_⟩,
    ⟨by simp [chiralBlochDx], by simp [chiralBlochDy], ?_⟩,
    ⟨by simp [chiralBlochDx], by simp [chiralBlochDy], ?_⟩⟩
  · simp only [chiralBlochDz, hP0_ne, ↓reduceIte]
    rw [hdP0, Real.cos_pi, Real.cos_zero]; field_simp [h0.ne']; ring
  · simp only [chiralBlochDz, h0P_ne, ↓reduceIte]
    rw [hd0P, Real.cos_pi, Real.cos_zero]; field_simp [h0.ne']; ring
  · simp only [chiralBlochDz, hPP_ne, ↓reduceIte]
    rw [hdPP, Real.cos_pi]; field_simp [sub_ne_zero.mpr h1.ne']; ring

/-- Topological parity signature: the product of the four `d_z` signs at `(0, 0), (π, 0),
(0, π), (π, π)` equals `-1`, witnessing an odd Chern number for every `lam ∈ (0, 1)`. -/
theorem chiralBloch_trim_sign_product {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    chiralBlochDz lam 0 0 * chiralBlochDz lam Real.pi 0 *
      chiralBlochDz lam 0 Real.pi * chiralBlochDz lam Real.pi Real.pi = -1 := by
  obtain ⟨⟨_, _, h00⟩, ⟨_, _, hP0⟩, ⟨_, _, h0P⟩, ⟨_, _, hPP⟩⟩ :=
    chiralBloch_at_trims h0 h1
  rw [h00, hP0, h0P, hPP]; norm_num

/-! ### Continuity and non-differentiability at the gapless point `(0, 0)` -/

private lemma cos_pos_nhds_zero :
    ∀ᶠ p : ℝ × ℝ in nhds (0, 0), 0 < Real.cos p.1 ∧ 0 < Real.cos p.2 :=
  ((Real.continuous_cos.comp continuous_fst).continuousAt.eventually (lt_mem_nhds (by simp))).and
    ((Real.continuous_cos.comp continuous_snd).continuousAt.eventually (lt_mem_nhds (by simp)))

private lemma chiralDetReal_ge_two_sq_one_sub_cos {lam kx ky : ℝ} (hcy_pos : 0 < Real.cos ky) :
    2 * lam ^ 2 * (1 - Real.cos ky) ≤ chiralDetReal lam kx ky := by
  have hcx : 0 ≤ 1 - Real.cos kx := sub_nonneg.mpr (Real.cos_le_one kx)
  have hcy : 0 ≤ 1 - Real.cos ky := sub_nonneg.mpr (Real.cos_le_one ky)
  have hP : 0 ≤ 4 * (1 - lam) ^ 2 * (1 - Real.cos kx) * (1 - Real.cos ky) := by positivity
  have hle : 1 - Real.cos ky ≤ 1 - Real.cos kx * Real.cos ky := by
    nlinarith [Real.cos_le_one kx, hcy_pos]
  unfold chiralDetReal; nlinarith [sq_nonneg lam]

/-- Continuity of `d_x(lam, k)` at `(0, 0)`. Source: arXiv:1405.0447, line 330. -/
theorem chiralBlochDx_tendsto_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    Filter.Tendsto (fun p : ℝ × ℝ => chiralBlochDx lam p.1 p.2) (nhds (0, 0)) (nhds 0) := by
  have hdom : Filter.Tendsto (fun p : ℝ × ℝ => 2 * (1 - lam) / lam * |Real.sin p.1|)
      (nhds (0, 0)) (nhds 0) := by
    simpa using ((continuous_abs.comp (Real.continuous_sin.comp
      (continuous_fst (X := ℝ) (Y := ℝ)))).tendsto (0, 0)).const_mul (2 * (1 - lam) / lam)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [cos_pos_nhds_zero] with p ⟨_, hcy_pos⟩
  rw [Real.norm_eq_abs, chiralBlochDx, abs_div, abs_neg]
  by_cases hdet : chiralDetReal lam p.1 p.2 = 0
  · rw [hdet, abs_zero, div_zero]; positivity
  · have hdet_pos : 0 < chiralDetReal lam p.1 p.2 :=
      lt_of_le_of_ne (chiralDetReal_nonneg lam p.1 p.2) (Ne.symm hdet)
    rw [abs_of_pos hdet_pos, div_le_iff₀ hdet_pos]
    have h1c : 0 ≤ 1 - Real.cos p.2 := sub_nonneg.mpr (Real.cos_le_one p.2)
    have habs : |4 * lam * (1 - lam) * Real.sin p.1 * (1 - Real.cos p.2)| =
        4 * lam * (1 - lam) * |Real.sin p.1| * (1 - Real.cos p.2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos h0, abs_of_pos (sub_pos.mpr h1), abs_of_nonneg h1c]
    have hmul : 2 * (1 - lam) / lam * |Real.sin p.1| * (2 * lam ^ 2 * (1 - Real.cos p.2)) =
        4 * lam * (1 - lam) * |Real.sin p.1| * (1 - Real.cos p.2) := by field_simp [h0.ne']; ring
    rw [habs, ← hmul]
    exact mul_le_mul_of_nonneg_left (chiralDetReal_ge_two_sq_one_sub_cos hcy_pos) (by positivity)

/-- Continuity of `d_y(lam, k)` at `(0, 0)`. Source: arXiv:1405.0447, line 330. -/
theorem chiralBlochDy_tendsto_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    Filter.Tendsto (fun p : ℝ × ℝ => chiralBlochDy lam p.1 p.2) (nhds (0, 0)) (nhds 0) := by
  have hswap : Filter.Tendsto (fun p : ℝ × ℝ => -chiralBlochDx lam p.2 p.1)
      (nhds (0, 0)) (nhds 0) := by
    have hcont : Filter.Tendsto (fun p : ℝ × ℝ => (p.2, p.1)) (nhds (0, 0)) (nhds (0, 0)) := by
      simpa using (continuous_snd.prodMk continuous_fst).tendsto ((0 : ℝ), (0 : ℝ))
    simpa using ((chiralBlochDx_tendsto_zero h0 h1).comp hcont).neg
  refine hswap.congr fun p => ?_
  simp only [chiralBlochDx, chiralBlochDy, chiralDetReal, neg_div, neg_neg]
  exact congrArg₂ (· / ·) (by ring) (by ring)

/-- Continuity of `d_z(lam, k)` at `(0, 0)`: `d_z(lam, k) → -1` as `k → (0, 0)`.
Source: arXiv:1405.0447, line 330. -/
theorem chiralBlochDz_tendsto_neg_one {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    Filter.Tendsto (fun p : ℝ × ℝ => chiralBlochDz lam p.1 p.2) (nhds (0, 0)) (nhds (-1)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hdom : Filter.Tendsto
      (fun p : ℝ × ℝ => 4 * (1 - lam) ^ 2 / lam ^ 2 * (1 - Real.cos p.1))
      (nhds (0, 0)) (nhds 0) := by
    have hcos : Filter.Tendsto (fun p : ℝ × ℝ => 1 - Real.cos p.1) (nhds (0, 0)) (nhds 0) := by
      simpa using ((Real.continuous_cos.comp (continuous_fst (X := ℝ) (Y := ℝ))).tendsto
        ((0 : ℝ), (0 : ℝ))).const_sub (1 : ℝ)
    simpa using hcos.const_mul (4 * (1 - lam) ^ 2 / lam ^ 2)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [cos_pos_nhds_zero] with p ⟨_, hcy_pos⟩
  rw [Real.norm_eq_abs, sub_neg_eq_add]
  have hcx : 0 ≤ 1 - Real.cos p.1 := sub_nonneg.mpr (Real.cos_le_one p.1)
  by_cases hdet : chiralDetReal lam p.1 p.2 = 0
  · simp only [chiralBlochDz, hdet, ↓reduceIte, neg_add_cancel, abs_zero]; positivity
  · have hdet_pos : 0 < chiralDetReal lam p.1 p.2 :=
      lt_of_le_of_ne (chiralDetReal_nonneg lam p.1 p.2) (Ne.symm hdet)
    have hadd : chiralBlochDz lam p.1 p.2 + 1 =
        8 * (1 - lam) ^ 2 * (1 - Real.cos p.1) * (1 - Real.cos p.2) /
          chiralDetReal lam p.1 p.2 := by
      simp only [chiralBlochDz, hdet, ↓reduceIte]; field_simp [hdet]; unfold chiralDetReal; ring
    have hcy : 0 ≤ 1 - Real.cos p.2 := sub_nonneg.mpr (Real.cos_le_one p.2)
    have hnn : 0 ≤ 8 * (1 - lam) ^ 2 * (1 - Real.cos p.1) * (1 - Real.cos p.2) := by positivity
    rw [hadd, abs_of_nonneg (div_nonneg hnn hdet_pos.le), div_le_iff₀ hdet_pos]
    have hmul : 4 * (1 - lam) ^ 2 / lam ^ 2 * (1 - Real.cos p.1) *
        (2 * lam ^ 2 * (1 - Real.cos p.2)) =
        8 * (1 - lam) ^ 2 * (1 - Real.cos p.1) * (1 - Real.cos p.2) := by field_simp [h0.ne']; ring
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left (chiralDetReal_ge_two_sq_one_sub_cos hcy_pos) (by positivity)

private lemma chiralBlochDx_diag_eq {lam : ℝ} (t : ℝ) :
    chiralBlochDx lam t t = -(4 * lam * (1 - lam) * Real.sin t) /
      (4 * (1 - lam) ^ 2 * (1 - Real.cos t) + 2 * lam ^ 2 * (1 + Real.cos t)) := by
  by_cases hc : Real.cos t = 1
  · have hs : Real.sin t = 0 := by nlinarith [Real.sin_sq_add_cos_sq t]
    simp [chiralBlochDx, hs]
  · have h1c : 1 - Real.cos t ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
    simp only [chiralBlochDx, chiralDetReal]
    rw [show 4 * (1 - lam) ^ 2 * (1 - Real.cos t) * (1 - Real.cos t) +
          2 * lam ^ 2 * (1 - Real.cos t * Real.cos t) = (1 - Real.cos t) *
          (4 * (1 - lam) ^ 2 * (1 - Real.cos t) + 2 * lam ^ 2 * (1 + Real.cos t)) by ring,
      show -(4 * lam * (1 - lam) * Real.sin t * (1 - Real.cos t)) =
          (1 - Real.cos t) * (-(4 * lam * (1 - lam) * Real.sin t)) by ring,
      mul_div_mul_left _ _ h1c]

/-- Non-analyticity / chiral singularity at `(0, 0)`: `d_x(lam, ·)` vanishes along both axes,
yet its diagonal derivative equals `-(1 - lam) / lam ≠ 0`, so `d_x` is not Fréchet
differentiable at `(0, 0)`. Source: arXiv:1405.0447, lines 331–332. -/
theorem chiralBlochDx_not_differentiableAt_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ¬ DifferentiableAt ℝ (fun p : ℝ × ℝ => chiralBlochDx lam p.1 p.2) (0, 0) := by
  intro ⟨L, hL⟩
  have h1g : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) 0 := by
    convert (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt.hasDerivAt (x := (0 : ℝ)) using 1
      <;> rfl
  have h2g : HasDerivAt (fun t : ℝ => ((0 : ℝ), t)) (0, 1) 0 := by
    convert (ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt.hasDerivAt (x := (0 : ℝ)) using 1
      <;> rfl
  have hdg : HasDerivAt (fun t : ℝ => (t, t)) (1, 1) 0 := by
    convert (ContinuousLinearMap.inl ℝ ℝ ℝ +
      ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt.hasDerivAt (x := (0 : ℝ)) using 1
    · ext t <;> simp
    · simp
  have haxis1 : HasDerivAt (fun t : ℝ => chiralBlochDx lam t 0) (L (1, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℝ))) (0 : ℝ) hL h1g
  have haxis2 : HasDerivAt (fun t : ℝ => chiralBlochDx lam 0 t) (L (0, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((0 : ℝ), t)) (0 : ℝ) hL h2g
  have hL10 : L (1, 0) = 0 :=
    haxis1.unique ((show (fun t : ℝ => chiralBlochDx lam t 0) = fun _ => 0 by
      ext t; simp [chiralBlochDx]) ▸ hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hL01 : L (0, 1) = 0 :=
    haxis2.unique ((show (fun t : ℝ => chiralBlochDx lam 0 t) = fun _ => 0 by
      ext t; simp [chiralBlochDx]) ▸ hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hdiagL : HasDerivAt (fun t : ℝ => chiralBlochDx lam t t) 0 0 := by
    have hL11 : L (1, 1) = 0 := by
      rw [show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by ext <;> simp, map_add, hL10, hL01,
        add_zero]
    have h := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, t)) (0 : ℝ) hL hdg
    rwa [hL11] at h
  have hdiag_val : HasDerivAt (fun t : ℝ => chiralBlochDx lam t t) (-(1 - lam) / lam) 0 := by
    simp_rw [chiralBlochDx_diag_eq]
    have hnum : HasDerivAt (fun t : ℝ => -(4 * lam * (1 - lam) * Real.sin t))
        (-(4 * lam * (1 - lam))) 0 := by
      simpa [mul_neg, neg_mul] using (Real.hasDerivAt_sin 0).const_mul (-(4 * lam * (1 - lam)))
    have hden : HasDerivAt
        (fun t : ℝ => 4 * (1 - lam) ^ 2 * (1 - Real.cos t) + 2 * lam ^ 2 * (1 + Real.cos t))
        0 0 := by
      have h1d : HasDerivAt (fun t : ℝ => 1 - Real.cos t) 0 0 := by
        simpa using (Real.hasDerivAt_cos 0).const_sub (1 : ℝ)
      have h2d : HasDerivAt (fun t : ℝ => 1 + Real.cos t) 0 0 := by
        simpa using (Real.hasDerivAt_cos 0).const_add (1 : ℝ)
      convert (h1d.const_mul (4 * (1 - lam) ^ 2)).add (h2d.const_mul (2 * lam ^ 2)) using 1; ring
    have hden0 : 4 * (1 - lam) ^ 2 * (1 - Real.cos 0) + 2 * lam ^ 2 * (1 + Real.cos 0) ≠ 0 := by
      rw [Real.cos_zero]; nlinarith [sq_pos_of_pos h0]
    convert hnum.div hden hden0 using 1
    simp only [Real.sin_zero, Real.cos_zero]; field_simp [h0.ne']; ring
  have hcontra : (0 : ℝ) = -(1 - lam) / lam := hdiagL.unique hdiag_val
  have hneg : -(1 - lam) / lam < 0 := div_neg_of_neg_of_pos (by linarith) h0
  linarith

/-- Non-analyticity / chiral singularity at `(0, 0)` for `d_y(lam, ·)`.
Source: arXiv:1405.0447, lines 331–332. -/
theorem chiralBlochDy_not_differentiableAt_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ¬ DifferentiableAt ℝ (fun p : ℝ × ℝ => chiralBlochDy lam p.1 p.2) (0, 0) := by
  intro hdiff
  apply chiralBlochDx_not_differentiableAt_zero h0 h1
  have hswap : DifferentiableAt ℝ (fun p : ℝ × ℝ => (p.2, p.1)) ((0 : ℝ), (0 : ℝ)) :=
    differentiableAt_snd.prodMk differentiableAt_fst
  have hcomp : DifferentiableAt ℝ (fun p : ℝ × ℝ => -chiralBlochDy lam p.2 p.1) (0, 0) :=
    (DifferentiableAt.comp (g := fun p : ℝ × ℝ => chiralBlochDy lam p.1 p.2)
      (f := fun p : ℝ × ℝ => (p.2, p.1)) ((0 : ℝ), (0 : ℝ)) hdiff hswap).neg
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
  simp only [chiralBlochDx, chiralBlochDy, chiralDetReal, neg_div]
  exact congrArg Neg.neg (congrArg₂ (· / ·) (by ring) (by ring))

end TNLean.PEPS
