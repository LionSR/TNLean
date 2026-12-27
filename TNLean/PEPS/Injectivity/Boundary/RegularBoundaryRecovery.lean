/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryMarginals
public import QICLean.Analysis.TraceNorm.TraceDistance
public import QICLean.Algebra.Kronecker.TensorMap
public import QICLean.Channel.KrausMap.SupportCompletion
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Sharp local recovery error on a regular boundary

For the virtual state of Schuch, Cirac and Pérez-García (arXiv:1001.3807,
Theorem 6.9), a channel on the middle register cannot restore correlations
with the first after the last is lost. The invariant projector accepts the
true state certainly and every recovered state with probability `1 / |G|`.
Preparing the uniform state attains the resulting lower bound.

## References

* Fawzi and Renner, arXiv:1410.0664 (recovery in fidelity for general states).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Matrix Entropy.MarginalPhase
open scoped Kronecker ComplexOrder MatrixOrder

namespace TNLean.PEPS.RegularBoundary

/-- Trace norm from a positive and negative part with orthogonal supports. -/
theorem traceNorm_orthogonal_sub {X : Type*} [Fintype X] [DecidableEq X]
    {A B : Matrix X X ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) (hab : A * B = 0) :
    traceNorm (A - B) = A.trace.re + B.trace.re := by
  have hba : B * A = 0 := by
    simpa [ha.isHermitian.eq, hb.isHermitian.eq] using congrArg Matrix.conjTranspose hab
  have he : CFC.abs (A - B) = A + B := by
    rw [CFC.abs, Matrix.star_eq_conjTranspose, (ha.isHermitian.sub hb.isHermitian).eq]
    refine CFC.sqrt_unique ?_ (nonneg_iff_posSemidef.mpr (ha.add hb))
    simp [add_mul, mul_add, sub_mul, mul_sub, hab, hba]
  rw [traceNorm_eq_re_trace_abs, he, trace_add, Complex.add_re]

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- The exact trace distance to white noise. The boundary can have just one leg. -/
theorem traceDistance_mixed (n : ℕ) :
    traceDistance (regularBoundaryDensity (G := G) n) (mixed _) =
      1 - (Fintype.card G : ℝ)⁻¹ := by
  let q := (Fintype.card G : ℂ)
  have hq1 : 1 ≤ q := by
    unfold q
    exact_mod_cast (show 1 ≤ Fintype.card G from Fintype.card_pos)
  let P := regularBoundaryProjector (G := G) (n + 1)
  have hp : IsStarProjection P :=
    ⟨regularBoundaryProjector_mul_self _, regularBoundaryProjector_conjTranspose _⟩
  let ρ := regularBoundaryDensity (G := G) n
  let A := (1 - q⁻¹) • ρ
  let B := (q ^ (n + 1))⁻¹ • (1 - P)
  have ha : A.PosSemidef :=
    (regularBoundaryDensity_posSemidef n).smul (sub_nonneg.mpr (inv_le_one_of_one_le₀ hq1))
  have hb : B.PosSemidef := (nonneg_iff_posSemidef.mp hp.one_sub_nonneg).smul
    (by have := zero_le_one.trans hq1; positivity)
  have hab : A * B = 0 := by
    simp only [A, B, ρ, regularBoundaryDensity, Matrix.smul_mul, Matrix.mul_smul]
    rw [hp.mul_one_sub_self, smul_zero, smul_zero, smul_zero]
  have he : ρ - mixed _ = A - B := by
    have hc : (Fintype.card (Fin (n + 1) → G) : ℂ) = q ^ (n + 1) := by
      simp [q]
    simp only [A, B, ρ, regularBoundaryDensity, mixed, hc, P, pow_succ, _root_.mul_inv_rev,
      sub_smul, smul_sub, smul_smul, one_mul, q]
    abel
  have ht := congrArg Matrix.trace he
  rw [trace_sub, trace_sub, trace_mixed, show ρ.trace = 1 from trace_regularBoundaryDensity n] at ht
  have ha' : A.trace = 1 - q⁻¹ := by
    unfold A
    rw [trace_smul, show ρ.trace = 1 from trace_regularBoundaryDensity n,
      smul_eq_mul, mul_one]
  rw [traceDistance, he, traceNorm_orthogonal_sub ha hb hab, (sub_eq_zero.mp
    (ht.symm.trans (sub_self 1))).symm, ha']
  simp [q]

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] (e : Fin (n + 1) ≃ I ⊕ J ⊕ K)

/-- Even allowing an arbitrary density on `BC`, leaving `A` uniformly mixed and
independent costs at least `1 - 1 / |G|`. -/
theorem traceDistance_product [Nonempty I]
    (σ : Matrix ((J → G) × (K → G)) ((J → G) × (K → G)) ℂ)
    (hs : σ.PosSemidef) (ht : σ.trace = 1) :
    1 - (Fintype.card G : ℝ)⁻¹ ≤ traceDistance (triple e) (mixed (I → G) ⊗ₖ σ) := by
  let P := (regularBoundaryProjector (G := G) (n + 1)).submatrix (tripleEquiv e) (tripleEquiv e)
  have hp : IsStarProjection P := by
    constructor
    · change P * P = P
      unfold P
      rw [submatrix_mul_equiv, regularBoundaryProjector_mul_self]
    · change Pᴴ = P
      unfold P
      rw [conjTranspose_submatrix, regularBoundaryProjector_conjTranspose]
  have hρ : (triple (G := G) e).trace = 1 := by
    rw [triple, trace_submatrix_equiv, trace_regularBoundaryDensity]
  have hPρ : (P * triple e).trace = 1 := by
    change (P * (((Fintype.card G : ℂ) ^ n)⁻¹ • P)).trace = 1
    rw [Matrix.mul_smul, hp.isIdempotentElem.eq]
    exact hρ
  have hP : P = (Fintype.card G : ℂ) ^ n • triple e := by
    change P = (Fintype.card G : ℂ) ^ n • (((Fintype.card G : ℂ) ^ n)⁻¹ • P)
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have hPs : (P * (mixed (I → G) ⊗ₖ σ)).trace = (Fintype.card G : ℂ)⁻¹ := by
    have hc := Fintype.card_congr (tripleEquiv (G := G) e)
    rw [Fintype.card_prod, Fintype.card_fun (α := Fin (n + 1)), Fintype.card_fin] at hc
    rw [hP, mixed, smul_kronecker, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
      ← trace_partialTraceLeft_mul, marginalBC, mixed, Matrix.smul_mul, Matrix.one_mul,
      trace_smul, ht]
    simp only [smul_eq_mul, mul_one, ← mul_inv, ← Nat.cast_mul, hc, Nat.cast_pow]
    rw [pow_succ]
    field_simp
  have hd := re_trace_mul_sub_le_traceDistance (triple_posSemidef (G := G) e).isHermitian
    (mixed_posSemidef.kronecker hs).isHermitian
    (by rw [hρ, trace_kronecker, trace_mixed, ht, mul_one]) hp.nonneg hp.le_one
  rw [hPρ, hPs] at hd
  simpa using hd

variable [Nonempty I] [Nonempty K]

/-- Every channel on `B` alone has this lower bound, measured in half trace norm. -/
theorem recovery_bound
    (R : Matrix (J → G) (J → G) ℂ →ₗ[ℂ]
      Matrix ((J → G) × (K → G)) ((J → G) × (K → G)) ℂ) (hR : IsChannel R) :
    1 - (Fintype.card G : ℝ)⁻¹ ≤
      traceDistance (triple e) (idTensorMap R (marginalXU (triple e))) := by
  rw [marginalAB, mixed_prod, idTensorMap_kronecker]
  exact traceDistance_product e _ (hR.map_posSemidef mixed_posSemidef)
    ((hR.tp _).trans trace_mixed)

omit [Nonempty I] in
/-- Discarding `B` and preparing uniform `BC` is an optimal recovery channel. -/
theorem recovery_attained :
    ∃ R : Matrix (J → G) (J → G) ℂ →ₗ[ℂ]
      Matrix ((J → G) × (K → G)) ((J → G) × (K → G)) ℂ,
      IsChannel R ∧ idTensorMap R (marginalXU (triple e)) = mixed _ ∧
        traceDistance (triple e) (idTensorMap R (marginalXU (triple e))) =
          1 - (Fintype.card G : ℝ)⁻¹ := by
  refine ⟨tracePrepareMap (mixed _), tracePrepareMap_isChannel _ mixed_posSemidef trace_mixed, ?_⟩
  rw [marginalAB, mixed_prod (X := I → G) (Y := J → G), idTensorMap_kronecker,
    tracePrepareMap_apply, trace_mixed, one_smul, ← mixed_prod]
  refine ⟨rfl, ?_⟩
  have hm : mixed _ = (mixed (Fin (n + 1) → G)).submatrix (tripleEquiv e) (tripleEquiv e) := by
    ext x y
    simp [mixed, Matrix.one_apply, Fintype.card_congr (tripleEquiv (G := G) e)]
  rw [hm, triple, traceDistance_submatrix_equiv _
    (regularBoundaryDensity_posSemidef n).isHermitian mixed_posSemidef.isHermitian,
    traceDistance_mixed]

end TNLean.PEPS.RegularBoundary
