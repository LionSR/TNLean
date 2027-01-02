/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Periodic.Labelled

/-!
# Projecting all spins outside a labelled region

The unnormalized conditional kets are the columns of the cut matrix.
Their smaller marginals add up to the original one. This identity lets
us choose the measurement before we know which test we will evaluate.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection

variable {B V W : Type} [Fintype B] [Fintype W] [DecidableEq V] {q : ℕ}

/-- The outcome of reading all spins except those labelled by `e`. -/
abbrev Outcome (e : B ↪ V) (q : ℕ) :=
  ComplConfig (Qudits V q) (Finset.univ.map e)

variable (e : B ↪ V)

/-- Insert the remaining free variables into a measured configuration. -/
noncomputable def fill (z : Outcome e q) (x : B → Fin q) : V → Fin q :=
  (cutEquiv (Qudits V q) (Finset.univ.map e)).symm (windowConfigEquiv e x, z)

theorem fill_in (z : Outcome e q) (x : B → Fin q) (b : B) :
    fill e z x (e b) = x b :=
  (cutEquiv_symm_apply_mem (windowConfigEquiv (X := Qudits V q) e x) z
    (windowEquiv e b).property).trans (windowConfigEquiv_apply_windowEquiv (X := Qudits V q) e x b)

theorem fill_out (z : Outcome e q) (x : B → Fin q) {v : V} (hv : v ∉ Finset.univ.map e) :
    fill e z x v = z ⟨v, hv⟩ :=
  cutEquiv_symm_apply_not_mem _ _ hv

/-- A single (unnormalized) product-basis outcome. -/
noncomputable def slice (ψ : Ket V q) (z : Outcome e q) : Ket B q :=
  WithLp.toLp 2 fun x ↦ ψ (fill e z x)

variable [Fintype V]

theorem marginal_eq_sum (ψ : Ket V q) :
    marginal e ψ = ∑ z, vecMulVec (slice e ψ z).ofLp (star (slice e ψ z).ofLp) := by
  ext i j
  rw [marginal, submatrix_apply, regionState_eq_cutMatrix_mul_conjTranspose,
    Matrix.mul_apply, Matrix.sum_apply]
  rfl

variable [DecidableEq B]

/-- Duality in the labels of the smaller system. -/
theorem trace_marginal_mul (ψ : Ket V q) (K : Density B q) :
    (marginal e ψ * K).trace =
      inner ℂ ψ (toEuclideanLin (placeAlong (X := Qudits V q) e K) ψ) := by
  exact trace_regionState_submatrix_mul (windowConfigEquiv (X := Qudits V q) e).symm ψ K

/-- Born weights sum to the initial squared norm, including at zero outcomes. -/
theorem sum_norm_slice (ψ : Ket V q) : ∑ z, ‖slice e ψ z‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have ht := congrArg Matrix.trace (marginal_eq_sum e ψ)
  rw [marginal, trace_submatrix_equiv, trace_regionState, trace_sum] at ht
  simp only [trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_sum] at ht
  exact Complex.ofReal_injective ht.symm

/-- Projecting a larger exterior and forgetting the outcome is invisible on the test. -/
theorem marginal_trans (w : W ↪ B) (ψ : Ket V q) :
    marginal (w.trans e) ψ = ∑ z, marginal w (slice e ψ z) := by
  classical
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro K
  rw [trace_marginal_mul, ← placeAlong_placeAlong, ← trace_marginal_mul, marginal_eq_sum,
    Matrix.sum_mul, trace_sum, Matrix.sum_mul, trace_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [trace_marginal_mul, inner_toEuclideanLin_eq_trace]


end TNLean.PEPS.Approximation.Projection
