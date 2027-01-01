/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.Branch
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Marginals in a common set of labels

A fixed finite label type allows comparison between different system
sizes. The marginal is the usual regional state in window coordinates.
We also give a sitewise matrix-entry formula. Tracing an unobserved
spin identifies the two configurations at that spin.
-/

@[expose] public section

open ManyBody Matrix
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Periodic

abbrev Density (W : Type) (q : ℕ) := Matrix (W → Fin q) (W → Fin q) ℂ

variable {V W : Type} {q : ℕ}

section Marginal

variable [Fintype V] [DecidableEq V] [Fintype W]

/-- QICLean's regional state, with rows and columns indexed by test configurations. -/
noncomputable def marginal (e : W ↪ V) (ψ : Ket V q) : Density W q :=
  let f := windowConfigEquiv (X := Qudits V q) e
  (regionState ψ (Finset.univ.map e)).submatrix f f

theorem traceNorm_marginal [DecidableEq W] (e : W ↪ V) {ψ : Ket V q} (hψ : ‖ψ‖ = 1) :
    traceNorm (marginal e ψ) = 1 := by
  let f := windowConfigEquiv (X := Qudits V q) e
  change traceNorm (reindex f.symm f.symm (regionState ψ (Finset.univ.map e))) = 1
  rw [traceNorm_reindex,
    traceNorm_eq_re_trace_of_posSemidef (regionState_posSemidef ..),
    trace_regionState_eq_one hψ, Complex.one_re]

end Marginal

namespace Test

/-- A relation describes which labels see each spin. It will be the
graph of a partial injection when a test contains some filler spins. -/
def Fits (S : W → V → Prop) (x y : W → Fin q) (v : V) (z : Fin q × Fin q) : Prop :=
  (∀ i, S i v → z = (x i, y i)) ∧ ((¬∃ i, S i v) → z.1 = z.2)

open Classical in
noncomputable def factor (S : W → V → Prop) (x y : W → Fin q) (v : V) (z : Fin q × Fin q) : ℂ :=
  if Fits S x y v z then 1 else 0

theorem factor_one {S : W → V → Prop} {x y : W → Fin q} {v : V} {z : Fin q × Fin q}
    (h : Fits S x y v z) : factor S x y v z = 1 := ite_eq_left h

theorem factor_zero {S : W → V → Prop} {x y : W → Fin q} {v : V} {z : Fin q × Fin q}
    (h : ¬Fits S x y v z) : factor S x y v z = 0 := ite_eq_right h

/-- The two physical coefficients in a density matrix. -/
def pair (ψ : Ket V q) (u : V → Fin q × Fin q) : ℂ :=
  ψ (fun v ↦ (u v).1) * conj (ψ (fun v ↦ (u v).2))

variable [Fintype V] [DecidableEq V]

/-- Evaluate all constrained and traced spins of the patch. -/
noncomputable def evaluate (S : W → V → Prop) (ψ : Ket V q) : Density W q :=
  fun x y ↦ ∑ u : V → Fin q × Fin q, pair ψ u * ∏ v, factor S x y v (u v)

section Glue

omit [Fintype V]

variable [Fintype W] (e : W ↪ V) (x y : W → Fin q)

private noncomputable def glue (x : W → Fin q)
    (a : ComplConfig (Qudits V q) (Finset.univ.map e)) : V → Fin q :=
  (cutEquiv (Qudits V q) (Finset.univ.map e)).symm (windowConfigEquiv e x, a)

private theorem glue_in (a : ComplConfig (Qudits V q) (Finset.univ.map e)) (i : W) :
    glue e x a (e i) = x i := by
  exact (cutEquiv_symm_apply_mem (windowConfigEquiv (X := Qudits V q) e x) a
    (windowEquiv e i).property).trans
      (windowConfigEquiv_apply_windowEquiv (X := Qudits V q) e x i)

private theorem glue_out (a : ComplConfig (Qudits V q) (Finset.univ.map e)) {v : V}
    (h : v ∉ Finset.univ.map e) : glue e x a v = a ⟨v, h⟩ :=
  cutEquiv_symm_apply_not_mem _ _ h

private noncomputable def gluePair (a : ComplConfig (Qudits V q) (Finset.univ.map e))
    (v : V) : Fin q × Fin q := (glue e x a v, glue e y a v)

private theorem injective_gluePair : Function.Injective (gluePair e x y) := by
  intro a b h
  funext v
  have he := congrArg Prod.fst (congrFun h v.val)
  simpa only [gluePair, glue_out _ _ _ v.property] using he

private theorem fits_gluePair (a : ComplConfig (Qudits V q) (Finset.univ.map e)) (v : V) :
    Fits (fun i w ↦ e i = w) x y v (gluePair e x y a v) := by
  refine ⟨fun i hi ↦ ?_, fun h ↦ ?_⟩
  · subst v
    exact Prod.ext (glue_in e x a i) (glue_in e y a i)
  · have hv : v ∉ Finset.univ.map e := by simpa using h
    exact (glue_out e x a hv).trans (glue_out e y a hv).symm

private theorem range_gluePair (u : V → Fin q × Fin q)
    (hu : ∀ v, Fits (fun i w ↦ e i = w) x y v (u v)) : u ∈ Set.range (gluePair e x y) := by
  let a : ComplConfig (Qudits V q) (Finset.univ.map e) := fun v ↦ (u v.val).1
  refine ⟨a, funext fun v ↦ ?_⟩
  by_cases h : ∃ i, e i = v
  · obtain ⟨i, rfl⟩ := h
    exact ((fits_gluePair e x y a (e i)).1 i rfl).trans ((hu _).1 i rfl).symm
  · have hv : v ∉ Finset.univ.map e := by simpa using h
    exact Prod.ext (glue_out e x a hv) ((glue_out e y a hv).trans ((hu v).2 h))

end Glue

variable [Fintype W] (e : W ↪ V)

/-- For a complete injection the formula is the ordinary regional state. -/
theorem marginal_eq (ψ : Ket V q) :
    marginal e ψ = evaluate (fun i v ↦ e i = v) ψ := by
  ext x y
  rw [marginal, submatrix_apply, regionState_eq_cutMatrix_mul_conjTranspose, Matrix.mul_apply]
  refine Fintype.sum_of_injective _ (injective_gluePair e x y) _ _ ?_ ?_
  · intro u hu
    have he := mt (range_gluePair e x y u) hu
    obtain ⟨v, hv⟩ := not_forall.mp he
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (factor_zero hv), mul_zero]
  · intro a
    rw [Finset.prod_eq_one fun v _ ↦ factor_one (fits_gluePair e x y a v), mul_one]
    rfl

end Test

end TNLean.PEPS.Approximation.Periodic
