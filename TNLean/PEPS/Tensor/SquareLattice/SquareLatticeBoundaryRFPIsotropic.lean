/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Projection.PosSemidefSupport
import TNLean.PEPS.Tensor.SquareLattice.SquareLatticeBoundaryRFP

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

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace TNLean
namespace PEPS

variable {d D : ℕ}

/-! ### Auxiliary Frobenius-trace, sum, and spectral identities -/

private theorem trace_mul_conjTranspose_eq_sum_normSq {n : Type*} [Fintype n]
    (M : Matrix n n ℂ) :
    (M * Mᴴ).trace = ((∑ i : n, ∑ j : n, Complex.normSq (M i j) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_sum]

private theorem eq_zero_of_trace_mul_conjTranspose_re_eq_zero {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : (M * Mᴴ).trace.re = 0) : M = 0 := by
  rw [trace_mul_conjTranspose_eq_sum_normSq, Complex.ofReal_re] at hM
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hM i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hi j
      (Finset.mem_univ j))

private theorem pow_eq_self_of_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P * P = P) {N : ℕ} (hN : 0 < N) : P ^ N = P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN)
  clear hN
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, hP]

private theorem exists_unit_sq_eq {c : ℂ} (hc : Complex.normSq c = 1) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ * ζ = c := by
  by_cases hneg : c = -1
  · exact ⟨Complex.I, Complex.norm_I, by rw [hneg, Complex.I_mul_I]⟩
  · have hpos : 0 < Complex.normSq (c + 1) :=
      Complex.normSq_pos.mpr fun h ↦ hneg (eq_neg_of_add_eq_zero_left h)
    let r : ℝ := Real.sqrt (Complex.normSq (c + 1))
    have hr_sq : r * r = Complex.normSq (c + 1) := Real.mul_self_sqrt hpos.le
    have hmul : c * (starRingEnd ℂ) (c + 1) = c + 1 := by
      rw [map_add, map_one, mul_add, mul_one, Complex.mul_conj, hc, Complex.ofReal_one, add_comm]
    refine ⟨(c + 1) / (r : ℂ), ?_, ?_⟩
    · have hsq : ‖(c + 1) / (r : ℂ)‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, map_div₀, Complex.normSq_ofReal, hr_sq, div_self hpos.ne']
      nlinarith [norm_nonneg ((c + 1) / (r : ℂ))]
    · have hden : (r : ℂ) * (r : ℂ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne')
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne')
      rw [div_mul_div_comm, div_eq_iff hden, ← Complex.ofReal_mul, hr_sq, ← Complex.mul_conj]
      calc (c + 1) * (c + 1) = (c + 1) * (c * (starRingEnd ℂ) (c + 1)) := by rw [hmul]
        _ = c * ((c + 1) * (starRingEnd ℂ) (c + 1)) := by ring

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

private theorem sum_comm_2_2 {α₁ α₂ β₁ β₂ M : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂] [AddCommMonoid M]
    (f : α₁ → α₂ → β₁ → β₂ → M) :
    (∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, f a₁ a₂ b₁ b₂) =
      ∑ b₁, ∑ b₂, ∑ a₁, ∑ a₂, f a₁ a₂ b₁ b₂ := by
  rw [← Fintype.sum_prod_type' (f := fun a₁ a₂ ↦ ∑ b₁, ∑ b₂, f a₁ a₂ b₁ b₂)]
  simp_rw [← Fintype.sum_prod_type' (f := fun b₁ b₂ ↦ f _ _ b₁ b₂)]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private theorem sum_kronecker_right {ι m n : Type*} [Fintype ι]
    (P : ι → Matrix m m ℂ) (Q : Matrix n n ℂ) : (∑ i, P i) ⊗ₖ Q = ∑ i, P i ⊗ₖ Q := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

private theorem sum_kronecker_left {ι m n : Type*} [Fintype ι]
    (P : Matrix m m ℂ) (Q : ι → Matrix n n ℂ) : P ⊗ₖ (∑ i, Q i) = ∑ i, P ⊗ₖ Q i := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

private theorem list_ofFn_prod_const_local {n : Type*} [Fintype n] [DecidableEq n]
    (N : ℕ) (M : Matrix n n ℂ) : (List.ofFn fun _ : Fin N ↦ M).prod = M ^ N := by
  rw [List.ofFn_const, List.prod_replicate]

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
  let hBBh := Matrix.isHermitian_mul_conjTranspose_self B
  let P := hBBh.supportProj
  have hPh : Pᴴ = P := hBBh.supportProj_isHermitian.eq
  have hPidem : P * P = P := hBBh.supportProj_idem
  have hPB : P * B = B := Matrix.supportProj_mul_conjTranspose_mul_self B
  have hBP : B * P = P := by
    obtain ⟨W, hW⟩ := hBBh.exists_supportProj_eq_mul
    calc B * P = B * (B * Bᴴ * W) := by rw [← hW]
      _ = (B * B) * (Bᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = B * Bᴴ * W := by rw [hB_idem]; simp only [Matrix.mul_assoc]
      _ = P := hW.symm
  let R := P * B * (1 - P)
  have hB_decomp : B = P + R := by
    dsimp [R]; rw [hPB, Matrix.mul_sub, Matrix.mul_one, hBP, add_sub_cancel]
  have hRP : R * Pᴴ = 0 := by
    dsimp [R]; rw [hPh, Matrix.mul_assoc (P * B), Matrix.sub_mul, Matrix.one_mul, hPidem,
      sub_self, Matrix.mul_zero]
  have hPR : P * Rᴴ = 0 := by
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hRP
  have hBB_decomp : B * Bᴴ = P + R * Rᴴ := by
    rw [show B * Bᴴ = (P + R) * (P + R)ᴴ by rw [← hB_decomp], Matrix.conjTranspose_add,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hPR, hRP, hPh, hPidem, add_zero, zero_add]
  have htr_re : (1 : ℝ) = ((B * Bᴴ).rank : ℝ) + (R * Rᴴ).trace.re := by
    have htr : (1 : ℂ) = ((B * Bᴴ).rank : ℂ) + (R * Rᴴ).trace := by
      rw [← hB_tr, show (B * Bᴴ).trace = (P + R * Rᴴ).trace from congrArg Matrix.trace hBB_decomp,
        Matrix.trace_add, hBBh.supportProj_trace]
    simpa using congrArg Complex.re htr
  have hR_nonneg : 0 ≤ (R * Rᴴ).trace.re := by
    rw [trace_mul_conjTranspose_eq_sum_normSq, Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hrank_ne_zero : (B * Bᴴ).rank ≠ 0 := by
    intro h0
    have hP0 : P = 0 := eq_zero_of_trace_mul_conjTranspose_re_eq_zero (by
      rw [hPh, hPidem, hBBh.supportProj_trace, h0, Nat.cast_zero, Complex.zero_re])
    rw [show B = 0 by rw [← hPB, hP0, Matrix.zero_mul], Matrix.zero_mul, Matrix.trace_zero] at hB_tr
    exact zero_ne_one hB_tr
  have hrank_eq : (B * Bᴴ).rank = 1 := by
    have hle : (B * Bᴴ).rank ≤ 1 := by exact_mod_cast (show ((B * Bᴴ).rank : ℝ) ≤ 1 by linarith)
    omega
  have hBP_eq : B = P := by
    rw [hB_decomp, eq_zero_of_trace_mul_conjTranspose_re_eq_zero (M := R)
      (by rw [hrank_eq, Nat.cast_one] at htr_re; linarith), add_zero]
  have hBtr_one : B.trace = 1 := by rw [hBP_eq, hBBh.supportProj_trace, hrank_eq, Nat.cast_one]
  exact ⟨by rw [hBP_eq, hPh], hBtr_one, fun N hN ↦ by
    rw [pow_eq_self_of_mul_self hB_idem hN, hBtr_one, Complex.normSq_one]⟩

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
  let c : ℂ := (B ^ 2).trace
  have hc_mul : c * (starRingEnd ℂ) c = 1 := by rw [Complex.mul_conj, h2, Complex.ofReal_one]
  have hM_tr : ((B - c • Bᴴ) * (B - c • Bᴴ)ᴴ).trace = 0 := by
    have hMM : (B - c • Bᴴ) * (B - c • Bᴴ)ᴴ =
        B * Bᴴ - (starRingEnd ℂ) c • (B * B) - c • (Bᴴ * Bᴴ) +
          (c * (starRingEnd ℂ) c) • (Bᴴ * B) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
        Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; abel
    have hB2 : (B * B).trace = c := by rw [← sq]
    have hBh2 : (Bᴴ * Bᴴ).trace = (starRingEnd ℂ) c := by
      rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, Complex.star_def, hB2]
    rw [hMM, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hB_tr, hB2, hBh2, Matrix.trace_mul_comm Bᴴ B, hB_tr, hc_mul,
      mul_comm ((starRingEnd ℂ) c) c, hc_mul]; ring
  have hB_eq_cBh : B = c • Bᴴ :=
    sub_eq_zero.mp (eq_zero_of_trace_mul_conjTranspose_re_eq_zero (by rw [hM_tr, Complex.zero_re]))
  obtain ⟨ζ, hζ_norm, hζ_sq⟩ := exists_unit_sq_eq h2
  have hζ_ns : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ_norm, one_pow]
  have hζ_mul : ζ * (starRingEnd ℂ) ζ = 1 := by rw [Complex.mul_conj, hζ_ns, Complex.ofReal_one]
  let H : Matrix (Fin D) (Fin D) ℂ := (starRingEnd ℂ) ζ • B
  have hH_herm : H.IsHermitian := by
    have hBh : Bᴴ = (starRingEnd ℂ) c • B := by
      rw [← one_smul ℂ Bᴴ, ← hc_mul, mul_comm, ← smul_smul, ← hB_eq_cBh]
    change Hᴴ = H; dsimp [H]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_conj, hBh, smul_smul]
    dsimp [c]; rw [← hζ_sq, map_mul, ← mul_assoc, hζ_mul, one_mul]
  have hB_eq_ζH : B = ζ • H := by dsimp [H]; rw [smul_smul, hζ_mul, one_smul]
  have hH2_tr : (H * H).trace = 1 := by
    rw [show H * H = H * Hᴴ by rw [hH_herm.eq],
      show (H * Hᴴ).trace = (ζ * (starRingEnd ℂ) ζ) * (B * Bᴴ).trace by
        simp only [H, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_conj,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul],
      hζ_mul, hB_tr, mul_one]
  have hH3_ns : Complex.normSq ((H ^ 3).trace) = 1 := by
    rwa [hB_eq_ζH, smul_pow, Matrix.trace_smul, smul_eq_mul, map_mul, map_pow, hζ_ns,
      one_pow, one_mul] at h3
  let U : Matrix (Fin D) (Fin D) ℂ := ↑hH_herm.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by
    have h := hH_herm.eigenvectorUnitary.2; rwa [Matrix.mem_unitaryGroup_iff'] at h
  let ev : Fin D → ℝ := hH_herm.eigenvalues
  have hspec : H = U * Matrix.diagonal (fun i : Fin D ↦ (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hH_herm.spectral_theorem
  have hpow_tr (k : ℕ) : (H ^ k).trace = ((∑ i : Fin D, ev i ^ k : ℝ) : ℂ) := by
    rw [hspec, matrix_pow_conj_unitary U _ hU k, Matrix.diagonal_pow, Matrix.trace_mul_cycle, hU,
      Matrix.one_mul, Matrix.trace_diagonal]; push_cast; rfl
  have hsum_sq : ∑ i : Fin D, ev i ^ 2 = 1 := by
    exact_mod_cast (show ((∑ i : Fin D, ev i ^ 2 : ℝ) : ℂ) = 1 by rw [← hpow_tr 2, sq, hH2_tr])
  have habs_sum3 : |∑ i : Fin D, ev i ^ 3| = 1 := by
    rw [hpow_tr 3, Complex.normSq_ofReal] at hH3_ns
    nlinarith [abs_nonneg (∑ i : Fin D, ev i ^ 3), sq_abs (∑ i : Fin D, ev i ^ 3),
      show (∑ i : Fin D, ev i ^ 3) ^ 2 = 1 by rw [sq]; exact hH3_ns]
  have hterm_nonneg (i : Fin D) : 0 ≤ ev i ^ 2 - |ev i| ^ 3 := by
    have hle : ev i ^ 2 ≤ 1 := by
      rw [← hsum_sq]; exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (ev j)) (Finset.mem_univ i)
    have habs : |ev i| ≤ 1 := by nlinarith [sq_abs (ev i), abs_nonneg (ev i)]
    rw [← sq_abs]; nlinarith [abs_nonneg (ev i)]
  have hsum_diff : ∑ i : Fin D, (ev i ^ 2 - |ev i| ^ 3) = 0 := by
    have htri : |∑ i : Fin D, ev i ^ 3| ≤ ∑ i : Fin D, |ev i| ^ 3 :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ abs_pow (ev i) 3)
    have hle : ∑ i : Fin D, |ev i| ^ 3 ≤ ∑ i : Fin D, ev i ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ sub_nonneg.mp (hterm_nonneg i)
    rw [Finset.sum_sub_distrib, hsum_sq]; linarith
  have hev_01 (i : Fin D) : |ev i| = 0 ∨ |ev i| = 1 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nonneg j).mp
      hsum_diff i (Finset.mem_univ i)
    have hfac : |ev i| ^ 2 * (1 - |ev i|) = 0 := by
      rw [show |ev i| ^ 2 * (1 - |ev i|) = |ev i| ^ 2 - |ev i| ^ 3 by ring, sq_abs, h0]
    rcases mul_eq_zero.mp hfac with hsq0 | h1
    · exact Or.inl (sq_eq_zero_iff.mp hsq0)
    · exact Or.inr (by linarith)
  obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : Fin D, ev i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_eq_zero (s := Finset.univ) (f := fun i : Fin D ↦ ev i ^ 2)
      fun i _ ↦ by rw [hall i]; norm_num]
  have hi₀_abs : |ev i₀| = 1 := (hev_01 i₀).resolve_left (abs_ne_zero.mpr hi₀_ne)
  have hi₀_sq : ev i₀ ^ 2 = 1 := by rw [← sq_abs, hi₀_abs, one_pow]
  have hev_other (i : Fin D) (hi : i ≠ i₀) : ev i = 0 := by
    have hle : ev i₀ ^ 2 + ev i ^ 2 ≤ 1 := by
      rw [← hsum_sq]
      exact Finset.add_le_sum (fun j _ ↦ sq_nonneg (ev j)) (Finset.mem_univ i₀)
        (Finset.mem_univ i) hi.symm
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (ev i)])
  let sc : ℂ := (ev i₀ : ℂ)
  have hsc_sq : sc * sc = 1 := by
    dsimp [sc]; rw [← Complex.ofReal_mul]; exact_mod_cast (show ev i₀ * ev i₀ = 1 by linarith)
  have hP_eq : sc • H = U * Matrix.diagonal (fun i : Fin D ↦
      if i ∈ ({i₀} : Finset (Fin D)) then (1 : ℂ) else 0) * star U := by
    rw [hspec, Matrix.star_eq_conjTranspose, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.diagonal_smul]
    congr 2; congr 1; ext i; simp only [Pi.smul_apply, smul_eq_mul, Finset.mem_singleton]
    by_cases hi : i = i₀
    · subst hi; simpa [sc] using hsc_sq
    · simp [hi, hev_other i hi]
  refine ⟨sc * ζ, ?_, sc • H, ?_, ?_, ?_, ?_⟩
  · dsimp [sc]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hi₀_abs, hζ_norm, mul_one]
  · rw [hP_eq]; exact (hH_herm.eigenvectorUnitary_indicator_isHermitian {i₀}).eq
  · rw [hP_eq]; exact hH_herm.eigenvectorUnitary_indicator_idem {i₀}
  · rw [hP_eq, hH_herm.eigenvectorUnitary_indicator_trace {i₀}]; simp
  · rw [smul_smul, hB_eq_ζH]; congr 1; rw [show sc * ζ * sc = (sc * sc) * ζ by ring, hsc_sq,
      one_mul]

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

private noncomputable def horizMatrix
    (A : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ) (u b : Fin D) (s : Fin d) :
    Matrix (Fin D) (Fin D) ℂ := Matrix.of fun l r ↦ A l r u b s

private noncomputable def vertMatrix
    (A : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ) (l r : Fin D) (s : Fin d) :
    Matrix (Fin D) (Fin D) ℂ := Matrix.of fun u b ↦ A l r u b s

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
  have hM_eq (u b : Fin D) (s : Fin d) :
      horizMatrix A u b s =
        ∑ u', ∑ b', (Qᴴ u u' * Q b' b) • (Q * vertMatrix A u' b' s * Qᴴ) := by
    ext l r
    simp only [horizMatrix, vertMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply]
    rw [hswap.axisSwap l r u b s]; simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm_2_2 fun l' r' u' b' ↦ Q l l' * A u' b' l' r' s * Qᴴ r' r * Qᴴ u u' * Q b' b]
    refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hU_block (u' b' : Fin D) (s₁ s₂ : Fin d) :
      U * (∑ m', vertMatrix A u' m' s₁ ⊗ₖ vertMatrix A m' b' s₂) * Uᴴ =
        (∑ s, V (s₁, s₂) s • vertMatrix A u' b' s) ⊗ₖ B := by
    ext ⟨a₁, a₂⟩ ⟨c₁, c₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, vertMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← hRFP.blocking u' b' a₁ a₂ c₁ c₂ s₁ s₂]; simp only [Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm_2_2 fun a'₁ a'₂ c'₁ c'₂ ↦ ∑ m', U (a₁, a₂) (a'₁, a'₂) *
      A u' m' a'₁ c'₁ s₁ * A m' b' a'₂ c'₂ s₂ * Uᴴ (c'₁, c'₂) (c₁, c₂)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmat (u b : Fin D) (s₁ s₂ : Fin d) :
      W * (∑ m : Fin D, horizMatrix A u m s₁ ⊗ₖ horizMatrix A m b s₂) * Wᴴ =
        (∑ s, V (s₁, s₂) s • horizMatrix A u b s) ⊗ₖ C := by
    let S (u' b' : Fin D) := ∑ m', vertMatrix A u' m' s₁ ⊗ₖ vertMatrix A m' b' s₂
    have hsum_m :
        (∑ m : Fin D, horizMatrix A u m s₁ ⊗ₖ horizMatrix A m b s₂) =
          (Q ⊗ₖ Q) * (∑ u', ∑ b', (Qᴴ u u' * Q b' b) • S u' b') * (Qᴴ ⊗ₖ Qᴴ) := by
      have hterm (m : Fin D) :
          horizMatrix A u m s₁ ⊗ₖ horizMatrix A m b s₂ =
            ∑ p : (Fin D × Fin D) × (Fin D × Fin D),
              ((Q p.2.1 m * Qᴴ m p.2.2) * (Qᴴ u p.1.1 * Q p.1.2 b)) •
                ((Q ⊗ₖ Q) * (vertMatrix A p.1.1 p.2.1 s₁ ⊗ₖ vertMatrix A p.2.2 p.1.2 s₂) *
                  (Qᴴ ⊗ₖ Qᴴ)) := by
        rw [hM_eq u m s₁, hM_eq m b s₂]
        simp_rw [sum_kronecker_right, sum_kronecker_left, Matrix.smul_kronecker,
          Matrix.kronecker_smul, smul_smul, Matrix.mul_kronecker_mul]
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u' _ ↦ ?_
        trans ∑ m', ∑ b', ∑ m'', (Qᴴ u u' * Q m' m * (Qᴴ m m'' * Q b' b)) •
            ((Q ⊗ₖ Q) * (vertMatrix A u' m' s₁ ⊗ₖ vertMatrix A m'' b' s₂) * (Qᴴ ⊗ₖ Qᴴ))
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
      simp_rw [hterm]; rw [Finset.sum_comm]
      have hcoll : ∀ p : (Fin D × Fin D) × (Fin D × Fin D),
          (∑ m : Fin D, ((Q p.2.1 m * Qᴴ m p.2.2) * (Qᴴ u p.1.1 * Q p.1.2 b)) •
            ((Q ⊗ₖ Q) * (vertMatrix A p.1.1 p.2.1 s₁ ⊗ₖ vertMatrix A p.2.2 p.1.2 s₂) *
              (Qᴴ ⊗ₖ Qᴴ))) =
          ((if p.2.1 = p.2.2 then (1 : ℂ) else 0) * (Qᴴ u p.1.1 * Q p.1.2 b)) •
            ((Q ⊗ₖ Q) * (vertMatrix A p.1.1 p.2.1 s₁ ⊗ₖ vertMatrix A p.2.2 p.1.2 s₂) *
              (Qᴴ ⊗ₖ Qᴴ)) := by
        rintro ⟨⟨u', b'⟩, ⟨m', m''⟩⟩
        rw [← Finset.sum_smul, ← Finset.sum_mul,
          show (∑ m : Fin D, Q m' m * Qᴴ m m'') = if m' = m'' then 1 else 0 by
            simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hQQh m') m'']
      simp_rw [hcoll]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, S]
    rw [hsum_m, hWh, hW_def]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Qᴴ ⊗ₖ Qᴴ) (Q ⊗ₖ Q), hQ2L, Matrix.one_mul]
    have hmid :
        U * ((∑ u', ∑ b', (Qᴴ u u' * Q b' b) • S u' b') *
            ((Qᴴ ⊗ₖ Qᴴ) * ((Q ⊗ₖ Q) * (Uᴴ * (Qᴴ ⊗ₖ Qᴴ))))) =
        (∑ u', ∑ b', (Qᴴ u u' * Q b' b) •
          ((∑ s, V (s₁, s₂) s • vertMatrix A u' b' s) ⊗ₖ B)) * (Qᴴ ⊗ₖ Qᴴ) := by
      rw [← Matrix.mul_assoc (Qᴴ ⊗ₖ Qᴴ) (Q ⊗ₖ Q), hQ2L, Matrix.one_mul]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun b' _ ↦ congrArg _ ?_
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_block u' b' s₁ s₂]
    have hterm2 (u' b' : Fin D) :
        (Q ⊗ₖ Q) * (((∑ s, V (s₁, s₂) s • vertMatrix A u' b' s) ⊗ₖ B) * (Qᴴ ⊗ₖ Qᴴ)) =
          ∑ s, V (s₁, s₂) s • ((Q * vertMatrix A u' b' s * Qᴴ) ⊗ₖ C) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_sum, Matrix.sum_mul, sum_kronecker_right]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_kronecker]
    rw [hmid]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hterm2,
      Finset.smul_sum, smul_smul]
    conv_rhs =>
      rw [sum_kronecker_right]; arg 2; ext s; rw [hM_eq u b s, Finset.smul_sum, sum_kronecker_right]
    simp_rw [Finset.smul_sum, sum_kronecker_right, Matrix.smul_kronecker, smul_smul]
    trans ∑ u', ∑ s, ∑ b',
        ((Qᴴ u u' * Q b' b) * V (s₁, s₂) s) • ((Q * vertMatrix A u' b' s * Qᴴ) ⊗ₖ C)
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
  intro l₁ l₂ r₁ r₂ u b s₁ s₂
  have hentry := congrFun (congrFun (hmat u b s₁ s₂) (l₁, l₂)) (r₁, r₂)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    horizMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at hentry
  rw [← hentry]; simp only [Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm_2_2 fun l'₁ l'₂ r'₁ r'₂ ↦ ∑ m, W (l₁, l₂) (l'₁, l'₂) *
    A l'₁ r'₁ u m s₁ * A l'₂ r'₂ m b s₂ * Wᴴ (r'₁, r'₂) (r₁, r₂)]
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
      simpa [U, hUh, mul_assoc] using sum_perm_blocking (u₁ + u₂, u₂) (b₁ + b₂, b₂)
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
  have hRFP : IsPEPSBoundaryRFP A U V B := ⟨hU, fin1_isometry, hB_tr, hblock⟩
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
      list_ofFn_prod_const_local, hE0_pow, Matrix.trace_smul, smul_eq_mul, hE0_tr, mul_one] at hdiag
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
  let c : ℝ := (Real.sqrt 2)⁻¹
  let cC : ℂ := (c : ℂ)
  have hc_sq_real : c * c = (1 / 2 : ℝ) := by
    dsimp [c]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hc_sq : cC * cC = (1 / 2 : ℂ) := by
    simpa [cC, Complex.ofReal_mul] using congrArg ((↑) : ℝ → ℂ) hc_sq_real
  let A : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 1 → ℂ :=
    fun l r u b _ ↦ if l = r ∧ u = b then cC else 0
  let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1
  let V : Matrix (Fin 1 × Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := cC • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hswap : IsAxisSwapInvariantPEPS A := fun l r u b _ ↦ by simp [A, and_comm]
  have hB_tr : (B * Bᴴ).trace = 1 := by
    simp only [B, cC, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      show (c : ℂ) * (c : ℂ) = 1 / 2 from hc_sq, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]; norm_num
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
      simpa [hU1, hUh1, mul_assoc] using sum_perm_blocking (u₁, u₂) (b₁, b₂)
        (fun u'₁ u'₂ b'₁ b'₂ m ↦ A l m u'₁ b'₁ s₁ * A m r u'₂ b'₂ s₂),
      Finset.sum_eq_single l]
    · simp only [A, V, B, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul, true_and]
      split_ifs <;> simp_all
    · intro m _ hne; simp [A, Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hRFP : IsPEPSBoundaryRFP A U V B := ⟨by simp [U], fin1_isometry, hB_tr, hblock⟩
  have hscale (N : ℕ) :
      rowTransferOperator A N (MPOTensor.mpo (localBoundaryMPOTensor A) N) =
        (2 : ℂ) ^ (2 - (N : ℤ)) • MPOTensor.mpo (localBoundaryMPOTensor A) N := by
    rw [hswap.rowTransferOperator_mpo_localBoundaryMPOTensor_eq_smul hRFP N]
    congr 1
    have htr : (B ^ N).trace = ((2 * c ^ N : ℝ) : ℂ) := by
      rw [show B ^ N = (cC ^ N) • (1 : Matrix (Fin 2) (Fin 2) ℂ) by dsimp [B]; rw [smul_pow,
        one_pow], Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      dsimp [cC]; push_cast; ring
    have hns : Complex.normSq ((B ^ N).trace) = (4 : ℝ) * (1 / 2 : ℝ) ^ N := by
      rw [htr, Complex.normSq_ofReal,
        show (2 * c ^ N) * (2 * c ^ N) = 4 * (c * c) ^ N by rw [mul_pow]; ring, hc_sq_real]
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
      simp [h1, h2, cC, Complex.conj_ofReal, show (c : ℂ) * (c : ℂ) = 1 / 2 from hc_sq]
  have hmpo_ne (N : ℕ) : MPOTensor.mpo (localBoundaryMPOTensor A) N ≠ 0 := by
    intro h0
    have hdiag := congrFun (congrFun h0 (fun _ ↦ 0)) (fun _ ↦ 0)
    rw [MPOTensor.mpo_apply, MPOTensor.mpoMatrixEntry, MPOTensor.evalWord_ofFn,
      list_ofFn_prod_const_local, hE0, smul_pow, one_pow, Matrix.trace_smul, Matrix.trace_one,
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
