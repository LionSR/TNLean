/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.SquareLattice.SquareLatticeBoundaryRFP
import QICLean.Algebra.Combinatorics.FinSumPermutation
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Real.ComplexSqrt

/-!
# Isotropic PEPS boundary row-transfer fixed points and exact dichotomy

This module establishes the isotropic row-transfer fixed-point theory for a
square-lattice PEPS tensor `A : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ`
satisfying `IsPEPSBoundaryRFP A U V B`, completing the scope analysis of
arXiv:1606.00608, Section 4.2, lines 709--729 (`PEPSTransfer`, `FigureDavid0`,
`FigureDavid1`, `FigureDavid2`).

## Main definitions

* `TNLean.PEPS.IsAxisSwapInvariantPEPS`: invariance under swapping `(l, r) ↔ (u, b)`.
* `TNLean.PEPS.IsUnitaryAxisSwapPEPS`: axis-swap symmetry intertwined by a unitary
  `Q ∈ U(D)` on horizontal bonds and `Q†` on vertical bonds.

## Main results

* `TNLean.PEPS.isHermitian_and_trace_eq_one_of_isIdempotent_of_trace_mul_conjTranspose_eq_one`,
  `TNLean.PEPS.normSq_trace_pow_eq_one_of_phase_idempotent_of_trace_mul_conjTranspose_eq_one`,
  `TNLean.PEPS.exists_phase_rankOne_orthogonalProjection_of_normSq_trace_pow_eq_one`,
  and `TNLean.PEPS.forall_normSq_trace_pow_eq_one_iff_phase_idempotent`: pure matrix
  characterization of unit-Frobenius-norm idempotents and unit-modulus trace powers.
* `TNLean.PEPS.IsAxisSwapInvariantPEPS.radialBlocking_of_isPEPSBoundaryRFP`,
  `TNLean.PEPS.IsUnitaryAxisSwapPEPS.radialBlocking_of_isPEPSBoundaryRFP`,
  `TNLean.PEPS.IsAxisSwapInvariantPEPS.rowTransferOperator_mpo_localBoundaryMPOTensor_eq_smul`,
  and `TNLean.PEPS.IsUnitaryAxisSwapPEPS.rowTransferOperator_mpo_localBoundaryMPOTensor_eq_smul`:
  derived radial blocking and the exact eigenvalue law `|tr(B^N)|²`.
* `TNLean.PEPS.IsUnitaryAxisSwapPEPS.isRowTransferFixedPoint_of_phase_idempotent`,
  `TNLean.PEPS.IsAxisSwapInvariantPEPS.isRowTransferFixedPoint_of_phase_idempotent`,
  `TNLean.PEPS.IsAxisSwapInvariantPEPS.isRowTransferFixedPoint_of_isIdempotent`,
  `TNLean.PEPS.IsUnitaryAxisSwapPEPS.isRowTransferFixedPoint_iff_phase_idempotent`,
  and `TNLean.PEPS.IsAxisSwapInvariantPEPS.isRowTransferFixedPoint_iff_phase_idempotent`:
  exact fixed-point invariance under phase-idempotence and the exact isotropic dichotomy.
* `TNLean.PEPS.exists_isotropic_isPEPSBoundaryRFP_isRowTransferFixedPoint` and
  `TNLean.PEPS.exists_isotropic_isPEPSBoundaryRFP_not_isRowTransferFixedPoint`:
  positive 2D scalar `ℤ₂` parity-vertex witness and sharp 2D double-line counterexample.

**Scope restriction (isotropy and phase-idempotence dichotomy):** For an isotropic
(`IsAxisSwapInvariantPEPS` or `IsUnitaryAxisSwapPEPS`, which requires equal bond dimensions
`Dₕ = Dᵥ`) solution of `IsPEPSBoundaryRFP A U V B` whose boundary MPOs at `N = 2, 3` are nonzero,
`localBoundaryMPOTensor A` yields an exact row-transfer fixed point for all `N ≥ 1`
(arXiv:1606.00608, lines 709--724) if and only if `B = ζ P` for a unit phase `ζ` and
a rank-one orthogonal projection `P`. Unitary-intertwined axis-swap isotropy is a sufficient
structural hypothesis enabling the derivation of radial blocking, while phase-idempotence is
necessary and sufficient given isotropy and nonvanishing boundary MPOs at `N = 2, 3`.
Documented in `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, Section 4.2,
  lines 709--729 (`PEPSTransfer`, `FigureDavid0`, `FigureDavid1`, `FigureDavid2`).
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker ComplexOrder Matrix.Norms.Frobenius

namespace TNLean
namespace PEPS

variable {d D : ℕ}

/-! ### Auxiliary Frobenius-trace, sum, and spectral identities -/

private theorem trace_mul_conjTranspose_re_nonneg {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    0 ≤ (X * Xᴴ).trace.re :=
  (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose X).trace_nonneg).1

/-- Equality in the Cauchy--Schwarz inequality for the trace form: if `X` and `Y` have Frobenius
norm at most one and `|tr(X Y†)| = 1`, then `X = tr(X Y†) Y`. -/
private theorem eq_trace_smul_of_norm_trace_eq_one {n : Type*} [Fintype n] {X Y : Matrix n n ℂ}
    (hX : (X * Xᴴ).trace.re ≤ 1) (hY : (Y * Yᴴ).trace.re ≤ 1)
    (h : ‖(X * Yᴴ).trace‖ = 1) : X = (X * Yᴴ).trace • Y := by
  set μ := (X * Yᴴ).trace with hμ
  have hYX : (Y * Xᴴ).trace = star μ := by
    rw [hμ, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hμμ : μ * star μ = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  have hexp : ((X - μ • Y) * (X - μ • Y)ᴴ).trace =
      (X * Xᴴ).trace + (Y * Yᴴ).trace - 2 := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, hYX, ← hμ]
    linear_combination ((Y * Yᴴ).trace - 2) * hμμ
  have hnonneg := (Matrix.posSemidef_self_mul_conjTranspose (X - μ • Y)).trace_nonneg
  have hre := congrArg Complex.re hexp
  rw [Complex.sub_re, Complex.add_re, Complex.re_ofNat] at hre
  refine sub_eq_zero.mp (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    (Complex.ext ?_ (Complex.nonneg_iff.mp hnonneg).2.symm))
  exact le_antisymm (by rw [Complex.zero_re]; linarith) (Complex.nonneg_iff.mp hnonneg).1

private theorem matrix_pow_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U M : Matrix n n ℂ) (hU : Uᴴ * U = 1) (N : ℕ) :
    (U * M * Uᴴ) ^ N = U * M ^ N * Uᴴ := by
  induction N with
  | zero => simp [mul_eq_one_comm.mp hU]
  | succ N ih =>
      rw [pow_succ, pow_succ, ih]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]

private theorem trace_pow_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U M : Matrix n n ℂ) (hU : Uᴴ * U = 1) (N : ℕ) :
    ((U * M * Uᴴ) ^ N).trace = (M ^ N).trace := by
  rw [matrix_pow_conj_unitary U M hU N, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

private theorem sum_perm_blocking {α : Type*} [Fintype α] [DecidableEq α]
    (p q : α × α) (g : α → α → α → α → α → ℂ) :
    (∑ u'₁, ∑ u'₂, ∑ b'₁, ∑ b'₂, ∑ m,
      (if (u'₁, u'₂) = p then (1 : ℂ) else 0) * g u'₁ u'₂ b'₁ b'₂ m *
      (if (b'₁, b'₂) = q then (1 : ℂ) else 0)) =
    ∑ m, g p.1 p.2 q.1 q.2 m := by
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun u'₁ u'₂ ↦ _)]
  have hinner (u' : α × α) :
      (∑ b'₁, ∑ b'₂, (if u' = p then (1 : ℂ) else 0) *
        (∑ m, g u'.1 u'.2 b'₁ b'₂ m) * (if (b'₁, b'₂) = q then (1 : ℂ) else 0)) =
      (if u' = p then (1 : ℂ) else 0) * ∑ m, g u'.1 u'.2 q.1 q.2 m := by
    rw [← Fintype.sum_prod_type' (f := fun b'₁ b'₂ ↦ _)]
    simp only [Prod.mk.eta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  simp_rw [Prod.mk.eta, hinner]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ### Unit-Frobenius-norm idempotents and unit-modulus trace powers -/

/-- A complex idempotent matrix `B` (`B² = B`) with unit squared Frobenius norm
`tr(B B†) = 1` is automatically a rank-one orthogonal projection: `B† = B`,
`tr(B) = 1`, and `‖tr(B^N)‖² = 1` for every `N > 0`.

Source: `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem isHermitian_and_trace_eq_one_of_isIdempotent_of_trace_mul_conjTranspose_eq_one
    (B : Matrix (Fin D) (Fin D) ℂ)
    (hB_idem : B * B = B) (hB_tr : (B * Bᴴ).trace = 1) :
    Bᴴ = B ∧ B.trace = 1 ∧ ∀ N : ℕ, 0 < N → Complex.normSq ((B ^ N).trace) = 1 := by
  have hidem : IsIdempotentElem B.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hB_idem]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, B.trace = r :=
    ⟨_, (Matrix.trace_mulVecLin_eq B).symm.trans
      (LinearMap.IsIdempotentElem.isProj_range _ hidem).trace⟩
  have hBB : (B * Bᴴᴴ).trace = r := by rw [Matrix.conjTranspose_conjTranspose, hB_idem, hr]
  have hB_tr' : (Bᴴ * Bᴴᴴ).trace = 1 := by
    rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm, hB_tr]
  have hr_le : r ≤ 1 := by
    have h := trace_mul_conjTranspose_re_nonneg (B - Bᴴ)
    have hBhB : (Bᴴ * Bᴴ).trace = r := by
      rw [← Matrix.conjTranspose_mul, hB_idem, Matrix.trace_conjTranspose, hr, star_natCast]
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_sub, hB_tr, hBB, hBhB, hB_tr'] at h
    norm_num at h
    exact_mod_cast (by linarith : (r : ℝ) ≤ 1)
  have hr_one : r = 1 := by
    refine le_antisymm hr_le (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_)
    have hzero := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hidem
      (by rw [Matrix.trace_mulVecLin_eq, hr, h0, Nat.cast_zero])
    have : B = 0 := Matrix.mulVec_injective (funext fun v ↦ by
      simpa using LinearMap.congr_fun hzero v)
    simp [this] at hB_tr
  rw [hr_one, Nat.cast_one] at hBB hr
  have hherm : B = Bᴴ := by
    have h := eq_trace_smul_of_norm_trace_eq_one (X := B) (Y := Bᴴ)
      (by rw [hB_tr, Complex.one_re]) (by rw [hB_tr', Complex.one_re]) (by rw [hBB, norm_one])
    rwa [hBB, one_smul] at h
  exact ⟨hherm.symm, hr, fun N hN ↦ by
    rw [IsIdempotentElem.pow_eq hB_idem (Nat.pos_iff_ne_zero.mp hN), hr, Complex.normSq_one]⟩

/-- Phase-idempotent corollary: if `B = ζ • P` for a unit scalar `ζ` and an
idempotent matrix `P` (`P² = P`), and `tr(B B†) = 1`, then `‖tr(B^N)‖² = 1` for
every `N > 0`.

Source: `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem normSq_trace_pow_eq_one_of_phase_idempotent_of_trace_mul_conjTranspose_eq_one
    (B : Matrix (Fin D) (Fin D) ℂ)
    (hB_phase : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ P : Matrix (Fin D) (Fin D) ℂ, P * P = P ∧ B = ζ • P)
    (hB_tr : (B * Bᴴ).trace = 1) :
    ∀ N : ℕ, 0 < N → Complex.normSq ((B ^ N).trace) = 1 := by
  rcases hB_phase with ⟨ζ, hζ_norm, P, hP_idem, rfl⟩
  have hζ_ns : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ_norm, one_pow]
  have hP_tr : (P * Pᴴ).trace = 1 := by
    have hζ_mul : ζ * star ζ = 1 := by
      rw [Complex.star_def, Complex.mul_conj, hζ_ns, Complex.ofReal_one]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hζ_mul,
      one_smul] at hB_tr
    exact hB_tr
  have hP :=
    isHermitian_and_trace_eq_one_of_isIdempotent_of_trace_mul_conjTranspose_eq_one P hP_idem hP_tr
  intro N hN
  rw [smul_pow, Matrix.trace_smul, smul_eq_mul, map_mul, map_pow, hζ_ns, one_pow, one_mul]
  exact hP.2.2 N hN

/-- Converse rigidity at `N = 2, 3`: if `tr(B B†) = 1` and
`‖tr(B²)‖² = ‖tr(B³)‖² = 1`, then `B = ζ • P` for a unit phase `ζ` and a
rank-one orthogonal projection `P` (`P† = P`, `P² = P`, `tr(P) = 1`).

Source: `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem exists_phase_rankOne_orthogonalProjection_of_normSq_trace_pow_eq_one
    (B : Matrix (Fin D) (Fin D) ℂ) (hB_tr : (B * Bᴴ).trace = 1)
    (h2 : Complex.normSq ((B ^ 2).trace) = 1) (h3 : Complex.normSq ((B ^ 3).trace) = 1) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ P : Matrix (Fin D) (Fin D) ℂ,
      Pᴴ = P ∧ P * P = P ∧ P.trace = 1 ∧ B = ζ • P := by
  have hnorm {z : ℂ} (hz : Complex.normSq z = 1) : ‖z‖ = 1 := by
    rwa [Complex.normSq_eq_norm_sq, pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero] at hz
  -- `B` is a unit multiple of its adjoint, and `B²` is a unit multiple of `B`.
  set c := (B ^ 2).trace with hc
  have hBc : B = c • Bᴴ := by
    have h := eq_trace_smul_of_norm_trace_eq_one (X := B) (Y := Bᴴ) (by simp [hB_tr])
      (by simp [Matrix.trace_mul_comm Bᴴ, hB_tr])
    rw [Matrix.conjTranspose_conjTranspose, ← sq] at h
    exact h (hnorm h2)
  have hμ : ‖((B * B) * Bᴴ).trace‖ = 1 := by
    have h : (B ^ 3).trace = c * ((B * B) * Bᴴ).trace := by
      rw [pow_succ, sq]; nth_rw 3 [hBc]; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    simpa [h, hnorm h2] using hnorm h3
  have hBB : ((B * B) * (B * B)ᴴ).trace.re ≤ 1 := by
    have hF (X : Matrix (Fin D) (Fin D) ℂ) : (X * Xᴴ).trace.re = ‖X‖ ^ 2 := by
      rw [Matrix.trace_mul_comm, Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq]
    have hB1 : ‖B‖ ^ 2 = 1 := by rw [← hF, hB_tr, Complex.one_re]
    rw [hF]
    calc ‖B * B‖ ^ 2 ≤ (‖B‖ * ‖B‖) ^ 2 := by gcongr; exact Matrix.frobenius_norm_mul B B
      _ = 1 := by rw [← sq, hB1, one_pow]
  have hsq := eq_trace_smul_of_norm_trace_eq_one hBB (by simp [hB_tr]) hμ
  set μ := ((B * B) * Bᴴ).trace
  have hμμ : μ * star μ = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]
  have hμμ' : star μ * μ = 1 := by rw [mul_comm, hμμ]
  have hP : (star μ • B) * (star μ • B) = star μ • B := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul, smul_smul, mul_assoc, hμμ', mul_one]
  have hPtr : ((star μ • B) * (star μ • B)ᴴ).trace = 1 := by
    rw [Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hμμ',
      one_smul, hB_tr]
  obtain ⟨hPh, hPt, -⟩ :=
    isHermitian_and_trace_eq_one_of_isIdempotent_of_trace_mul_conjTranspose_eq_one _ hP hPtr
  exact ⟨μ, hμ, star μ • B, hPh, hP, hPt, by rw [smul_smul, hμμ, one_smul]⟩

/-- Exact algebraic characterization of unit-modulus trace powers for a matrix `B`
with `tr(B B†) = 1`: `‖tr(B^N)‖² = 1` for every `N > 0` iff `B` is a unit-phase
multiple of an idempotent (automatically a rank-one orthogonal projection).

Source: `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem forall_normSq_trace_pow_eq_one_iff_phase_idempotent
    (B : Matrix (Fin D) (Fin D) ℂ) (hB_tr : (B * Bᴴ).trace = 1) :
    (∀ N : ℕ, 0 < N → Complex.normSq ((B ^ N).trace) = 1) ↔
      (∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ P : Matrix (Fin D) (Fin D) ℂ, P * P = P ∧ B = ζ • P) := by
  refine ⟨fun hall ↦ ?_, fun hp ↦
    normSq_trace_pow_eq_one_of_phase_idempotent_of_trace_mul_conjTranspose_eq_one B hp hB_tr⟩
  obtain ⟨ζ, hζ, P, _, hPidem, _, hB⟩ :=
    exists_phase_rankOne_orthogonalProjection_of_normSq_trace_pow_eq_one B hB_tr
      (hall 2 (by norm_num)) (hall 3 (by norm_num))
  exact ⟨ζ, hζ, P, hPidem, hB⟩

/-! ### Axis-swap symmetry and derived radial blocking -/

/-- Exact axis-swap (diagonal reflection) invariance of a square-lattice PEPS tensor:
swapping `(l, r)` and `(u, b)` leaves every entry unchanged.

Source: `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
def IsAxisSwapInvariantPEPS
    (A : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ) : Prop :=
  ∀ (l r u b : Fin D) (s : Fin d), A u b l r s = A l r u b s

/-- Unitary-intertwined axis-swap symmetry of a square-lattice PEPS tensor:
swapping `(l, r)` and `(u, b)` is intertwined by a unitary `Q ∈ U(D)` on horizontal
legs and `Q†` on vertical legs. Specializes to `IsAxisSwapInvariantPEPS` at `Q = 1`.

Source: `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
structure IsUnitaryAxisSwapPEPS
    (A : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ)
    (Q : Matrix (Fin D) (Fin D) ℂ) : Prop where
  /-- The bond-space intertwining operator `Q` is unitary. -/
  unitary : Qᴴ * Q = 1
  /-- Swapping horizontal and vertical legs is intertwined by `Q` and `Q†`. -/
  axisSwap : ∀ (l r u b : Fin D) (s : Fin d),
    A l r u b s =
      ∑ l', ∑ r', ∑ u', ∑ b',
        Q l l' * A u' b' l' r' s * Qᴴ r' r * Qᴴ u u' * Q b' b

/-- Every axis-swap invariant PEPS tensor satisfies `IsUnitaryAxisSwapPEPS A 1`. -/
theorem IsAxisSwapInvariantPEPS.isUnitaryAxisSwapPEPS
    {A : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ}
    (hswap : IsAxisSwapInvariantPEPS A) : IsUnitaryAxisSwapPEPS A 1 :=
  ⟨by simp, fun l r u b s ↦ by simp [Matrix.one_apply, hswap l r u b s]⟩

/-- Under `IsAxisSwapInvariantPEPS A`, horizontal blocking `IsPEPSBoundaryRFP A U V B`
immediately implies exact radial two-site blocking with `(W, V, C) = (U, V, B)`.

Source: arXiv:1606.00608, Section 4.2, lines 709--724 and
`docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem IsAxisSwapInvariantPEPS.radialBlocking_of_isPEPSBoundaryRFP
    {A : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ}
    {U : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ}
    {V : Matrix (Fin d × Fin d) (Fin d) ℂ} {B : Matrix (Fin D) (Fin D) ℂ}
    (hswap : IsAxisSwapInvariantPEPS A) (hRFP : IsPEPSBoundaryRFP A U V B) :
    ∀ (l₁ l₂ r₁ r₂ u b : Fin D) (s₁ s₂ : Fin d),
      ∑ l'₁, ∑ l'₂, ∑ r'₁, ∑ r'₂, ∑ m,
          U (l₁, l₂) (l'₁, l'₂) * A l'₁ r'₁ u m s₁ * A l'₂ r'₂ m b s₂ *
            Uᴴ (r'₁, r'₂) (r₁, r₂) =
        (∑ s, V (s₁, s₂) s * A l₁ r₁ u b s) * B l₂ r₂ := by
  intro l₁ l₂ r₁ r₂ u b s₁ s₂
  have hL :
      (∑ l'₁, ∑ l'₂, ∑ r'₁, ∑ r'₂, ∑ m, U (l₁, l₂) (l'₁, l'₂) *
        A l'₁ r'₁ u m s₁ * A l'₂ r'₂ m b s₂ * Uᴴ (r'₁, r'₂) (r₁, r₂)) =
      ∑ l'₁, ∑ l'₂, ∑ r'₁, ∑ r'₂, ∑ m, U (l₁, l₂) (l'₁, l'₂) *
        A u m l'₁ r'₁ s₁ * A m b l'₂ r'₂ s₂ * Uᴴ (r'₁, r'₂) (r₁, r₂) :=
    Finset.sum_congr rfl fun l'₁ _ ↦ Finset.sum_congr rfl fun l'₂ _ ↦
      Finset.sum_congr rfl fun r'₁ _ ↦ Finset.sum_congr rfl fun r'₂ _ ↦
      Finset.sum_congr rfl fun m _ ↦ by rw [hswap l'₁ r'₁ u m s₁, hswap l'₂ r'₂ m b s₂]
  have hR : (∑ s, V (s₁, s₂) s * A l₁ r₁ u b s) = ∑ s, V (s₁, s₂) s * A u b l₁ r₁ s :=
    Finset.sum_congr rfl fun s _ ↦ by rw [hswap l₁ r₁ u b s]
  rw [hL, hR]; exact hRFP.blocking u b l₁ l₂ r₁ r₂ s₁ s₂

/-- Under `IsUnitaryAxisSwapPEPS A Q`, horizontal blocking `IsPEPSBoundaryRFP A U V B`
implies exact radial two-site blocking with `W = (Q ⊗ Q) U (Q† ⊗ Q†)`, `V`, and
`C = Q B Q†`.

Source: `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem IsUnitaryAxisSwapPEPS.radialBlocking_of_isPEPSBoundaryRFP
    {A : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ} {Q : Matrix (Fin D) (Fin D) ℂ}
    {U : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ}
    {V : Matrix (Fin d × Fin d) (Fin d) ℂ} {B : Matrix (Fin D) (Fin D) ℂ}
    (hswap : IsUnitaryAxisSwapPEPS A Q) (hRFP : IsPEPSBoundaryRFP A U V B) :
    let W : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ := (Q ⊗ₖ Q) * U * (Qᴴ ⊗ₖ Qᴴ)
    let C : Matrix (Fin D) (Fin D) ℂ := Q * B * Qᴴ
    Wᴴ * W = 1 ∧
    ∀ (l₁ l₂ r₁ r₂ u b : Fin D) (s₁ s₂ : Fin d),
      ∑ l'₁, ∑ l'₂, ∑ r'₁, ∑ r'₂, ∑ m,
          W (l₁, l₂) (l'₁, l'₂) * A l'₁ r'₁ u m s₁ * A l'₂ r'₂ m b s₂ *
            Wᴴ (r'₁, r'₂) (r₁, r₂) =
        (∑ s, V (s₁, s₂) s * A l₁ r₁ u b s) * C l₂ r₂ := by
  intro W C
  have hQQh : Q * Qᴴ = 1 := mul_eq_one_comm.mp hswap.unitary
  have hQ2L : (Qᴴ ⊗ₖ Qᴴ) * (Q ⊗ₖ Q) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hswap.unitary, Matrix.one_kronecker_one]
  have hQ2R : (Q ⊗ₖ Q) * (Qᴴ ⊗ₖ Qᴴ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hQQh, Matrix.one_kronecker_one]
  have hW_def : W = (Q ⊗ₖ Q) * U * (Qᴴ ⊗ₖ Qᴴ) := rfl
  have hWh : Wᴴ = (Q ⊗ₖ Q) * Uᴴ * (Qᴴ ⊗ₖ Qᴴ) := by
    rw [hW_def]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [hWh, hW_def]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Qᴴ ⊗ₖ Qᴴ) (Q ⊗ₖ Q), hQ2L, Matrix.one_mul,
      ← Matrix.mul_assoc Uᴴ U, hRFP.unitary, Matrix.one_mul, hQ2R]
  -- For fixed horizontal legs, `M l r s` is the matrix of `A` in its vertical legs, `T u b s` the
  -- matrix of `A` in its last two legs, and `X l r s` collects the entries of `Q T(u, b) Q†`.
  let M (l r : Fin D) (s : Fin d) : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun u b ↦ A l r u b s
  let T (u b : Fin D) (s : Fin d) : Matrix (Fin D) (Fin D) ℂ := Q * M u b s * Qᴴ
  let X (l r : Fin D) (s : Fin d) : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun u b ↦ T u b s l r
  have hM (l r : Fin D) (s : Fin d) : M l r s = Qᴴ * X l r s * Q := by
    ext u b
    simp only [M, X, T, Matrix.of_apply, Matrix.mul_apply, hswap.axisSwap l r u b s,
      Finset.sum_mul, Finset.mul_sum]
    rw [Fintype.sum_last_two_first_four
      fun l' r' u' b' ↦ Q l l' * A u' b' l' r' s * Qᴴ r' r * Qᴴ u u' * Q b' b, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hblock (u b : Fin D) (s₁ s₂ : Fin d) :
      U * (∑ m, M u m s₁ ⊗ₖ M m b s₂) * Uᴴ = (∑ s, V (s₁, s₂) s • M u b s) ⊗ₖ B := by
    ext ⟨a₁, a₂⟩ ⟨c₁, c₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, M, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← hRFP.blocking u b a₁ a₂ c₁ c₂ s₁ s₂]; simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Fintype.sum_last_two_first_four fun a'₁ a'₂ c'₁ c'₂ ↦ ∑ m', U (a₁, a₂) (a'₁, a'₂) *
      A u m' a'₁ c'₁ s₁ * A m' b a'₂ c'₂ s₂ * Uᴴ (c'₁, c'₂) (c₁, c₂)]
    simp only [mul_assoc]
  have hblock' (u b : Fin D) (s₁ s₂ : Fin d) :
      W * (∑ m, T u m s₁ ⊗ₖ T m b s₂) * Wᴴ = (∑ s, V (s₁, s₂) s • T u b s) ⊗ₖ C := by
    have h := congrArg (fun Y ↦ (Q ⊗ₖ Q) * Y * (Qᴴ ⊗ₖ Qᴴ)) (hblock u b s₁ s₂)
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul] at h
    rw [← h, hWh, hW_def]
    simp only [T, Matrix.mul_kronecker_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (Qᴴ ⊗ₖ Qᴴ) (Q ⊗ₖ Q), hQ2L, Matrix.one_mul]
  intro l₁ l₂ r₁ r₂ u b s₁ s₂
  have hX : ∑ l'₁, ∑ l'₂, ∑ r'₁, ∑ r'₂, (W (l₁, l₂) (l'₁, l'₂) * Wᴴ (r'₁, r'₂) (r₁, r₂)) •
      (X l'₁ r'₁ s₁ * X l'₂ r'₂ s₂) = C l₂ r₂ • ∑ s, V (s₁, s₂) s • X l₁ r₁ s := by
    ext u b
    have h := congrFun (congrFun (hblock' u b s₁ s₂) (l₁, l₂)) (r₁, r₂)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul] at h
    simp only [X, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply,
      smul_eq_mul]
    rw [mul_comm, ← h]; simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Fintype.sum_last_two_first_four fun l'₁ l'₂ r'₁ r'₂ ↦ ∑ m, W (l₁, l₂) (l'₁, l'₂) *
      Wᴴ (r'₁, r'₂) (r₁, r₂) * (T u m s₁ l'₁ r'₁ * T m b s₂ l'₂ r'₂)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hprod (l r l' r' : Fin D) :
      M l r s₁ * M l' r' s₂ = Qᴴ * (X l r s₁ * X l' r' s₂) * Q := by
    simp only [hM, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᴴ, hQQh, Matrix.one_mul]
  have h := congrArg (fun Y ↦ Qᴴ * Y * Q) hX
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← hprod,
    ← hM] at h
  replace h := congrFun (congrFun h u) b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, M, Matrix.of_apply] at h
  rw [mul_comm, ← h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Eigenvalue law, fixed-point theorems, and exact isotropic dichotomy -/

section IsotropicFixedPoint

variable {A : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ} {Q : Matrix (Fin D) (Fin D) ℂ}
variable {U : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ}
variable {V : Matrix (Fin d × Fin d) (Fin d) ℂ} {B : Matrix (Fin D) (Fin D) ℂ}

/-- Under `IsUnitaryAxisSwapPEPS A Q` and `IsPEPSBoundaryRFP A U V B`, the $N$-site
boundary MPO is an exact eigenvector of `rowTransferOperator A N` with eigenvalue
`‖tr(B^N)‖²` for every `N ∈ ℕ`.

Source: arXiv:1606.00608, Section 4.2, lines 709--724 and
`docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem IsUnitaryAxisSwapPEPS.rowTransferOperator_mpo_localBoundaryMPOTensor_eq_smul
    (hswap : IsUnitaryAxisSwapPEPS A Q) (hRFP : IsPEPSBoundaryRFP A U V B) (N : ℕ) :
    rowTransferOperator A N (MPOTensor.mpo (localBoundaryMPOTensor A) N) =
      (Complex.normSq ((B ^ N).trace) : ℂ) • MPOTensor.mpo (localBoundaryMPOTensor A) N := by
  obtain ⟨hW, hrad⟩ := hswap.radialBlocking_of_isPEPSBoundaryRFP hRFP
  rw [PEPS.rowTransferOperator_mpo_localBoundaryMPOTensor_eq_smul A
    ((Q ⊗ₖ Q) * U * (Qᴴ ⊗ₖ Qᴴ)) V (Q * B * Qᴴ) hW hRFP.isometry hrad N,
    trace_pow_conj_unitary Q B hswap.unitary N]

/-- Under `IsAxisSwapInvariantPEPS A` and `IsPEPSBoundaryRFP A U V B`, the $N$-site
boundary MPO is an exact eigenvector of `rowTransferOperator A N` with eigenvalue
`‖tr(B^N)‖²` for every `N ∈ ℕ`.

Source: arXiv:1606.00608, Section 4.2, lines 709--724 and
`docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem IsAxisSwapInvariantPEPS.rowTransferOperator_mpo_localBoundaryMPOTensor_eq_smul
    (hswap : IsAxisSwapInvariantPEPS A) (hRFP : IsPEPSBoundaryRFP A U V B) (N : ℕ) :
    rowTransferOperator A N (MPOTensor.mpo (localBoundaryMPOTensor A) N) =
      (Complex.normSq ((B ^ N).trace) : ℂ) • MPOTensor.mpo (localBoundaryMPOTensor A) N :=
  PEPS.rowTransferOperator_mpo_localBoundaryMPOTensor_eq_smul A U V B hRFP.unitary hRFP.isometry
    (hswap.radialBlocking_of_isPEPSBoundaryRFP hRFP) N

/-- Under `IsUnitaryAxisSwapPEPS A Q` and `IsPEPSBoundaryRFP A U V B`, if `B` is
phase-idempotent (`B = ζ • P`, `‖ζ‖ = 1`, `P² = P`), then the boundary MPO is an
exact row-transfer fixed point for every `N > 0` and `localBoundaryMPOTensor A`
satisfies `MPOTensor.IsRFPViaTS`.

Source: arXiv:1606.00608, Section 4.2, lines 709--729 and
`docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem IsUnitaryAxisSwapPEPS.isRowTransferFixedPoint_of_phase_idempotent
    (hswap : IsUnitaryAxisSwapPEPS A Q) (hRFP : IsPEPSBoundaryRFP A U V B)
    (hB : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ P : Matrix (Fin D) (Fin D) ℂ, P * P = P ∧ B = ζ • P) :
    (∀ N : ℕ, 0 < N →
      IsRowTransferFixedPoint A N (MPOTensor.mpo (localBoundaryMPOTensor A) N)) ∧
      MPOTensor.IsRFPViaTS (localBoundaryMPOTensor A) := by
  refine ⟨fun N hN ↦ ?_, localBoundaryMPOTensor_isRFPViaTS hRFP⟩
  rw [IsRowTransferFixedPoint, hswap.rowTransferOperator_mpo_localBoundaryMPOTensor_eq_smul hRFP N,
    normSq_trace_pow_eq_one_of_phase_idempotent_of_trace_mul_conjTranspose_eq_one
      B hB hRFP.trace_insert N hN,
    Complex.ofReal_one, one_smul]

/-- Under `IsAxisSwapInvariantPEPS A` and `IsPEPSBoundaryRFP A U V B`, if `B` is
phase-idempotent, then the boundary MPO is an exact row-transfer fixed point for
every `N > 0` and `localBoundaryMPOTensor A` satisfies `MPOTensor.IsRFPViaTS`.

Source: arXiv:1606.00608, Section 4.2, lines 709--729 and
`docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem IsAxisSwapInvariantPEPS.isRowTransferFixedPoint_of_phase_idempotent
    (hswap : IsAxisSwapInvariantPEPS A) (hRFP : IsPEPSBoundaryRFP A U V B)
    (hB : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ P : Matrix (Fin D) (Fin D) ℂ, P * P = P ∧ B = ζ • P) :
    (∀ N : ℕ, 0 < N →
      IsRowTransferFixedPoint A N (MPOTensor.mpo (localBoundaryMPOTensor A) N)) ∧
      MPOTensor.IsRFPViaTS (localBoundaryMPOTensor A) :=
  hswap.isUnitaryAxisSwapPEPS.isRowTransferFixedPoint_of_phase_idempotent hRFP hB

/-- Under `IsAxisSwapInvariantPEPS A` and `IsPEPSBoundaryRFP A U V B`, if `B² = B`,
then the boundary MPO is an exact row-transfer fixed point for every `N > 0` and
`localBoundaryMPOTensor A` satisfies `MPOTensor.IsRFPViaTS` (with `tr(B) = 1`
derived automatically from `tr(B B†) = 1`).

Source: arXiv:1606.00608, Section 4.2, lines 709--729 and
`docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem IsAxisSwapInvariantPEPS.isRowTransferFixedPoint_of_isIdempotent
    (hswap : IsAxisSwapInvariantPEPS A) (hRFP : IsPEPSBoundaryRFP A U V B)
    (hB_idem : B * B = B) :
    (∀ N : ℕ, 0 < N →
      IsRowTransferFixedPoint A N (MPOTensor.mpo (localBoundaryMPOTensor A) N)) ∧
      MPOTensor.IsRFPViaTS (localBoundaryMPOTensor A) :=
  hswap.isRowTransferFixedPoint_of_phase_idempotent hRFP
    ⟨1, norm_one, B, hB_idem, (one_smul _ _).symm⟩

/-- **Exact isotropic dichotomy (unitary-intertwined form).** Under
`IsUnitaryAxisSwapPEPS A Q` and `IsPEPSBoundaryRFP A U V B`, assuming the boundary
MPOs at `N = 2, 3` are nonzero, the boundary MPO is an exact row-transfer fixed
point for every `N > 0` iff `B = ζ • P` for a unit phase `ζ` and a rank-one
orthogonal projection `P`.

Source: `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem IsUnitaryAxisSwapPEPS.isRowTransferFixedPoint_iff_phase_idempotent
    (hswap : IsUnitaryAxisSwapPEPS A Q) (hRFP : IsPEPSBoundaryRFP A U V B)
    (h2 : MPOTensor.mpo (localBoundaryMPOTensor A) 2 ≠ 0)
    (h3 : MPOTensor.mpo (localBoundaryMPOTensor A) 3 ≠ 0) :
    (∀ N : ℕ, 0 < N →
      IsRowTransferFixedPoint A N (MPOTensor.mpo (localBoundaryMPOTensor A) N)) ↔
      (∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ P : Matrix (Fin D) (Fin D) ℂ,
        Pᴴ = P ∧ P * P = P ∧ P.trace = 1 ∧ B = ζ • P) := by
  refine ⟨fun hfix ↦ ?_, fun ⟨ζ, hζ, P, _, hPidem, _, hB⟩ ↦
    (hswap.isRowTransferFixedPoint_of_phase_idempotent hRFP ⟨ζ, hζ, P, hPidem, hB⟩).1⟩
  have hns (N : ℕ) (hN : 0 < N) (hne : MPOTensor.mpo (localBoundaryMPOTensor A) N ≠ 0) :
      Complex.normSq ((B ^ N).trace) = 1 := by
    have heq : ((Complex.normSq ((B ^ N).trace) : ℂ) - 1) •
        MPOTensor.mpo (localBoundaryMPOTensor A) N = 0 := by
      rw [sub_smul, one_smul,
        ← hswap.rowTransferOperator_mpo_localBoundaryMPOTensor_eq_smul hRFP N, hfix N hN, sub_self]
    exact_mod_cast sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right hne)
  exact exists_phase_rankOne_orthogonalProjection_of_normSq_trace_pow_eq_one B hRFP.trace_insert
    (hns 2 (by norm_num) h2) (hns 3 (by norm_num) h3)

/-- **Exact isotropic dichotomy (axis-swap invariant form).** Under
`IsAxisSwapInvariantPEPS A` and `IsPEPSBoundaryRFP A U V B`, assuming the boundary
MPOs at `N = 2, 3` are nonzero, the boundary MPO is an exact row-transfer fixed
point for every `N > 0` iff `B = ζ • P` for a unit phase `ζ` and a rank-one
orthogonal projection `P`.

Source: `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem IsAxisSwapInvariantPEPS.isRowTransferFixedPoint_iff_phase_idempotent
    (hswap : IsAxisSwapInvariantPEPS A) (hRFP : IsPEPSBoundaryRFP A U V B)
    (h2 : MPOTensor.mpo (localBoundaryMPOTensor A) 2 ≠ 0)
    (h3 : MPOTensor.mpo (localBoundaryMPOTensor A) 3 ≠ 0) :
    (∀ N : ℕ, 0 < N →
      IsRowTransferFixedPoint A N (MPOTensor.mpo (localBoundaryMPOTensor A) N)) ↔
      (∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ P : Matrix (Fin D) (Fin D) ℂ,
        Pᴴ = P ∧ P * P = P ∧ P.trace = 1 ∧ B = ζ • P) :=
  hswap.isUnitaryAxisSwapPEPS.isRowTransferFixedPoint_iff_phase_idempotent hRFP h2 h3

end IsotropicFixedPoint

/-! ### Positive and sharp negative isotropic witnesses -/

private theorem fin1_isometry :
    (Matrix.of fun (_ : Fin 1 × Fin 1) (_ : Fin 1) ↦ (1 : ℂ))ᴴ *
      (Matrix.of fun (_ : Fin 1 × Fin 1) (_ : Fin 1) ↦ (1 : ℂ)) = 1 := by
  ext i j; fin_cases i; fin_cases j
  rw [Matrix.mul_apply, Matrix.one_apply_eq]; simp [Matrix.conjTranspose_apply]

/-- **Positive isotropic witness:** the 2D scalar `ℤ₂` parity-vertex PEPS tensor
(`d = 1`, `D = 2`, `A l r u b _ = if (l + r + u + b) % 2 = 0 then 1/2 else 0`)
with CNOT gate `U`, `V = 1`, and rank-one projection `B = (1/2) J` satisfies
`IsAxisSwapInvariantPEPS`, `IsPEPSBoundaryRFP`, `B² = B`, exact nonzero
`IsRowTransferFixedPoint` for every `N > 0`, and `IsRFPViaTS (localBoundaryMPOTensor A)`.

Source: `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem exists_isotropic_isPEPSBoundaryRFP_isRowTransferFixedPoint :
    ∃ (A : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 1 → ℂ)
      (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (V : Matrix (Fin 1 × Fin 1) (Fin 1) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ),
      IsAxisSwapInvariantPEPS A ∧
      IsPEPSBoundaryRFP A U V B ∧
      B * B = B ∧
      (∀ N : ℕ, 0 < N →
        IsRowTransferFixedPoint A N (MPOTensor.mpo (localBoundaryMPOTensor A) N) ∧
          MPOTensor.mpo (localBoundaryMPOTensor A) N ≠ 0) ∧
      MPOTensor.IsRFPViaTS (localBoundaryMPOTensor A) := by
  let A : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 1 → ℂ :=
    fun l r u b _ ↦ if (l.val + r.val + u.val + b.val) % 2 = 0 then (1 / 2 : ℂ) else 0
  let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun a a' ↦ if a' = (a.1 + a.2, a.2) then 1 else 0
  let V : Matrix (Fin 1 × Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ (1 / 2 : ℂ)
  have hA2 (l r u b : Fin 2) (s : Fin 1) :
      A l r u b s = if l + r + u + b = 0 then (1 / 2 : ℂ) else 0 := by
    fin_cases l <;> fin_cases r <;> fin_cases u <;> fin_cases b <;> rfl
  have hswap : IsAxisSwapInvariantPEPS A := fun l r u b _ ↦ by
    dsimp [A]; congr 1; congr 1; congr 1; omega
  have hU : Uᴴ * U = 1 := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, U,
      Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> simp [Fin.sum_univ_two]
  have hB_idem : B * B = B := by
    ext i j; simp only [Matrix.mul_apply, B, Matrix.of_apply, Fin.sum_univ_two]; norm_num
  have hB_tr : (B * Bᴴ).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, B,
      Matrix.of_apply, Fin.sum_univ_two]; norm_num
  have hblock : ∀ (l r u₁ u₂ b₁ b₂ : Fin 2) (s₁ s₂ : Fin 1),
      ∑ u'₁, ∑ u'₂, ∑ b'₁, ∑ b'₂, ∑ m, U (u₁, u₂) (u'₁, u'₂) * A l m u'₁ b'₁ s₁ *
        A m r u'₂ b'₂ s₂ * Uᴴ (b'₁, b'₂) (b₁, b₂) =
        (∑ s, V (s₁, s₂) s * A l r u₁ b₁ s) * B u₂ b₂ := by
    intro l r u₁ u₂ b₁ b₂ s₁ s₂
    have hUh (x y : Fin 2 × Fin 2) : Uᴴ x y = if x = (y.1 + y.2, y.2) then 1 else 0 := by
      simp only [Matrix.conjTranspose_apply, U, Matrix.of_apply]; split_ifs <;> simp
    rw [show (∑ u'₁, ∑ u'₂, ∑ b'₁, ∑ b'₂, ∑ m, U (u₁, u₂) (u'₁, u'₂) * A l m u'₁ b'₁ s₁ *
        A m r u'₂ b'₂ s₂ * Uᴴ (b'₁, b'₂) (b₁, b₂)) =
        ∑ m : Fin 2, A l m (u₁ + u₂) (b₁ + b₂) s₁ * A m r u₂ b₂ s₂ by
      simpa only [Matrix.of_apply, Prod.mk.injEq, ite_mul, one_mul, zero_mul,
        Matrix.conjTranspose_apply, RCLike.star_def, MonoidWithZeroHom.map_ite_one_zero, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_irrel, Fin.sum_univ_two, Fin.isValue,
        Finset.sum_const_zero, U] using sum_perm_blocking (u₁ + u₂, u₂) (b₁ + b₂, b₂)
        (fun u'₁ u'₂ b'₁ b'₂ m ↦ A l m u'₁ b'₁ s₁ * A m r u'₂ b'₂ s₂)]
    simp only [V, B, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, one_mul, hA2]
    have h2x (x : Fin 2) : x + x = 0 := by fin_cases x <;> rfl
    let m0 : Fin 2 := l + (u₁ + u₂) + (b₁ + b₂)
    rw [Finset.sum_eq_single m0]
    · have hm1 : l + m0 + (u₁ + u₂) + (b₁ + b₂) = 0 := by
        dsimp [m0]; rw [show l + (l + (u₁ + u₂) + (b₁ + b₂)) + (u₁ + u₂) + (b₁ + b₂) =
          (l + l) + ((u₁ + u₂) + (u₁ + u₂)) + ((b₁ + b₂) + (b₁ + b₂)) by abel,
          h2x l, h2x (u₁ + u₂), h2x (b₁ + b₂)]; simp
      have hm2 : m0 + r + u₂ + b₂ = l + r + u₁ + b₁ := by
        dsimp [m0]; rw [show l + (u₁ + u₂) + (b₁ + b₂) + r + u₂ + b₂ =
          l + r + u₁ + b₁ + (u₂ + u₂) + (b₂ + b₂) by abel, h2x u₂, h2x b₂]; simp
      simp only [hm1, ↓reduceIte, hm2]; split_ifs <;> ring
    · intro m _ hne
      have hne0 : l + m + (u₁ + u₂) + (b₁ + b₂) ≠ 0 := fun h0 ↦ hne <| by
        have hm : m + (l + l) + ((u₁ + u₂) + (u₁ + u₂)) + ((b₁ + b₂) + (b₁ + b₂)) =
            (l + m + (u₁ + u₂) + (b₁ + b₂)) + m0 := by dsimp [m0]; abel
        rw [h2x l, h2x (u₁ + u₂), h2x (b₁ + b₂), h0] at hm; simpa using hm
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne0 h).elim), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hRFP : IsPEPSBoundaryRFP A U V B := ⟨⟨hU, fin1_isometry, hblock⟩, hB_tr⟩
  have hfix := hswap.isRowTransferFixedPoint_of_isIdempotent hRFP hB_idem
  have hE0_entry (l l' r r' : Fin 2) :
      localBoundaryMPOTensor A (0, 0) (finProdFinEquiv (l, l')) (finProdFinEquiv (r, r')) =
        if l + l' = r + r' then (1 / 4 : ℂ) else 0 := by
    rw [localBoundaryMPOTensor_finProdFinEquiv_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hA2]
    fin_cases l <;> fin_cases l' <;> fin_cases r <;> fin_cases r' <;>
      simp [Fin.sum_univ_two, map_ofNat] <;> norm_num
  have hE0_sq : localBoundaryMPOTensor A (0, 0) * localBoundaryMPOTensor A (0, 0) =
      (1 / 2 : ℂ) • localBoundaryMPOTensor A (0, 0) := by
    refine Matrix.ext fun i j ↦ ?_
    obtain ⟨⟨l, l'⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨r, r'⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Matrix.smul_apply,
      smul_eq_mul]
    simp_rw [hE0_entry]
    fin_cases l <;> fin_cases l' <;> fin_cases r <;> fin_cases r' <;>
      simp [Fin.sum_univ_two] <;> norm_num
  have hE0_tr : (localBoundaryMPOTensor A (0, 0)).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [hE0_entry, ite_true, Fin.sum_univ_two]; norm_num
  have hE0_pow (k : ℕ) : localBoundaryMPOTensor A (0, 0) ^ (k + 1) =
      ((1 / 2 : ℂ) ^ k) • localBoundaryMPOTensor A (0, 0) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Matrix.smul_mul, hE0_sq, smul_smul, pow_succ]
  have hmpo_ne (N : ℕ) (hN : 0 < N) : MPOTensor.mpo (localBoundaryMPOTensor A) N ≠ 0 := by
    intro h0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN)
    have hdiag := congrFun (congrFun h0 (fun _ ↦ 0)) (fun _ ↦ 0)
    rw [MPOTensor.mpo_apply, MPOTensor.mpoMatrixEntry, MPOTensor.evalWord_ofFn,
      list_ofFn_prod_const, hE0_pow, Matrix.trace_smul, smul_eq_mul, hE0_tr, mul_one] at hdiag
    exact pow_ne_zero k (by norm_num : (1 / 2 : ℂ) ≠ 0) hdiag
  exact ⟨A, U, V, B, hswap, hRFP, hB_idem, fun N hN ↦ ⟨hfix.1 N hN, hmpo_ne N hN⟩, hfix.2⟩

/-- **Sharp isotropic non-unit-eigenvalue witness:** the 2D double-line PEPS tensor
(`d = 1`, `D = 2`, `A l r u b _ = if l = r ∧ u = b then (√2)⁻¹ else 0`) with
`U = 1`, `V = 1`, and `B = (√2)⁻¹ • 1` satisfies `IsAxisSwapInvariantPEPS A`,
`IsPEPSBoundaryRFP A U V B`, and `IsRFPViaTS (localBoundaryMPOTensor A)`, yet obeys
`rowTransferOperator A N (mpo (localBoundaryMPOTensor A) N) = 2^(2 - N) • mpo ...`.
It is fixed at `N = 2` and fails to be a row-transfer fixed point for every `N ≠ 2`.

Source: `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem exists_isotropic_isPEPSBoundaryRFP_not_isRowTransferFixedPoint :
    ∃ (A : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 1 → ℂ)
      (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (V : Matrix (Fin 1 × Fin 1) (Fin 1) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ),
      IsAxisSwapInvariantPEPS A ∧
      IsPEPSBoundaryRFP A U V B ∧
      MPOTensor.IsRFPViaTS (localBoundaryMPOTensor A) ∧
      (∀ N : ℕ,
        rowTransferOperator A N (MPOTensor.mpo (localBoundaryMPOTensor A) N) =
          (2 : ℂ) ^ (2 - (N : ℤ)) • MPOTensor.mpo (localBoundaryMPOTensor A) N) ∧
      IsRowTransferFixedPoint A 2 (MPOTensor.mpo (localBoundaryMPOTensor A) 2) ∧
      (∀ N : ℕ, N ≠ 2 →
        ¬ IsRowTransferFixedPoint A N (MPOTensor.mpo (localBoundaryMPOTensor A) N)) := by
  let A : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 1 → ℂ :=
    fun l r u b _ ↦ if l = r ∧ u = b then Complex.invSqrtTwo else 0
  let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1
  let V : Matrix (Fin 1 × Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := Complex.invSqrtTwo • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hswap : IsAxisSwapInvariantPEPS A := fun l r u b _ ↦ by simp [A, and_comm]
  have hB_tr : (B * Bᴴ).trace = 1 := by
    simp only [B, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_invSqrtTwo,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Complex.invSqrtTwo_mul_self,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; norm_num
  have hblock : ∀ (l r u₁ u₂ b₁ b₂ : Fin 2) (s₁ s₂ : Fin 1),
      ∑ u'₁, ∑ u'₂, ∑ b'₁, ∑ b'₂, ∑ m,
          U (u₁, u₂) (u'₁, u'₂) * A l m u'₁ b'₁ s₁ * A m r u'₂ b'₂ s₂ *
            Uᴴ (b'₁, b'₂) (b₁, b₂) =
        (∑ s, V (s₁, s₂) s * A l r u₁ b₁ s) * B u₂ b₂ := by
    intro l r u₁ u₂ b₁ b₂ s₁ s₂
    have hU1 (x y : Fin 2 × Fin 2) : U x y = if y = x then 1 else 0 := by
      simp [U, Matrix.one_apply, eq_comm]
    have hUh1 (x y : Fin 2 × Fin 2) : Uᴴ x y = if x = y then 1 else 0 := by
      simp [U, Matrix.one_apply, eq_comm]
    rw [show (∑ u'₁, ∑ u'₂, ∑ b'₁, ∑ b'₂, ∑ m, U (u₁, u₂) (u'₁, u'₂) * A l m u'₁ b'₁ s₁ *
        A m r u'₂ b'₂ s₂ * Uᴴ (b'₁, b'₂) (b₁, b₂)) =
        ∑ m : Fin 2, A l m u₁ b₁ s₁ * A m r u₂ b₂ s₂ by
      simpa only [hU1, Prod.mk.injEq, ite_mul, one_mul, zero_mul, Matrix.conjTranspose_apply,
        RCLike.star_def, MonoidWithZeroHom.map_ite_one_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_irrel, Fin.sum_univ_two, Fin.isValue,
        Finset.sum_const_zero] using sum_perm_blocking (u₁, u₂) (b₁, b₂)
        (fun u'₁ u'₂ b'₁ b'₂ m ↦ A l m u'₁ b'₁ s₁ * A m r u'₂ b'₂ s₂),
      Finset.sum_eq_single l]
    · simp only [A, V, B, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul, true_and]
      by_cases h1 : u₁ = b₁ <;> by_cases h2 : u₂ = b₂ <;> by_cases h3 : l = r <;>
        simp [h1, h2, h3]
    · intro m _ hne; simp [A, Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hRFP : IsPEPSBoundaryRFP A U V B := ⟨⟨by simp [U], fin1_isometry, hblock⟩, hB_tr⟩
  have hscale (N : ℕ) :
      rowTransferOperator A N (MPOTensor.mpo (localBoundaryMPOTensor A) N) =
        (2 : ℂ) ^ (2 - (N : ℤ)) • MPOTensor.mpo (localBoundaryMPOTensor A) N := by
    rw [hswap.rowTransferOperator_mpo_localBoundaryMPOTensor_eq_smul hRFP N]
    congr 1
    have htr : (B ^ N).trace = 2 * Complex.invSqrtTwo ^ N := by
      rw [show B ^ N = (Complex.invSqrtTwo ^ N) • (1 : Matrix (Fin 2) (Fin 2) ℂ) by
          dsimp [B]; rw [smul_pow, one_pow],
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      push_cast; ring
    have hns : Complex.normSq ((B ^ N).trace) = (4 : ℝ) * (1 / 2 : ℝ) ^ N := by
      rw [htr, map_mul, map_pow, Complex.normSq_eq_norm_sq Complex.invSqrtTwo,
        Complex.norm_invSqrtTwo_sq]
      norm_num
    rw [hns, zpow_sub₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_natCast]
    push_cast; rw [div_eq_mul_inv, one_mul, inv_pow, ← div_eq_mul_inv]; norm_num
  have hE0 : localBoundaryMPOTensor A (0, 0) =
      (1 / 2 : ℂ) • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ) := by
    refine Matrix.ext fun i j ↦ ?_
    obtain ⟨⟨l, l'⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨r, r'⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [localBoundaryMPOTensor_finProdFinEquiv_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two, A, and_true,
      show (0 : Fin 2) ≠ 1 by decide, and_false, ↓reduceIte]
    by_cases h1 : l = r <;> by_cases h2 : l' = r' <;>
      simp [h1, h2, Complex.invSqrtTwo_mul_self, one_div]
  have hmpo_ne (N : ℕ) : MPOTensor.mpo (localBoundaryMPOTensor A) N ≠ 0 := by
    intro h0
    have hdiag := congrFun (congrFun h0 (fun _ ↦ 0)) (fun _ ↦ 0)
    rw [MPOTensor.mpo_apply, MPOTensor.mpoMatrixEntry, MPOTensor.evalWord_ofFn,
      list_ofFn_prod_const, hE0, smul_pow, one_pow, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul] at hdiag
    exact mul_ne_zero (pow_ne_zero N (by norm_num : (1 / 2 : ℂ) ≠ 0))
      (by norm_num : ((4 : ℕ) : ℂ) ≠ 0) hdiag
  refine ⟨A, U, V, B, hswap, hRFP, localBoundaryMPOTensor_isRFPViaTS hRFP, hscale, ?_, ?_⟩
  · rw [IsRowTransferFixedPoint, hscale 2]; norm_num
  · intro N hN hfix
    have heq : ((2 : ℂ) ^ (2 - (N : ℤ)) - 1) •
        MPOTensor.mpo (localBoundaryMPOTensor A) N = 0 := by
      rw [sub_smul, one_smul, ← hscale N, hfix, sub_self]
    have hsc : (2 : ℂ) ^ (2 - (N : ℤ)) = 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right (hmpo_ne N))
    rw [zpow_sub₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_natCast,
      div_eq_one_iff_eq (pow_ne_zero N (by norm_num : (2 : ℂ) ≠ 0))] at hsc
    have hpow_eq : (2 : ℕ) ^ N = (2 : ℕ) ^ 2 := by
      have hcast : ((2 ^ N : ℕ) : ℂ) = ((4 : ℕ) : ℂ) := by
        rw [Nat.cast_pow]; norm_num at hsc ⊢; exact hsc.symm
      exact_mod_cast hcast
    exact hN (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow_eq)

end PEPS
end TNLean
