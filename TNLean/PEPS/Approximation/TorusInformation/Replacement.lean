/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusInformation.Symmetry
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.Exponential.AlmostInvariantProjection

/-!
# Replacing the state in a chart

Choose the physical eigenstate once. All local estimates in the chart
then transfer to it by restriction and the triangle inequality.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusInformation

open scoped InnerProductSpace

variable {A V W : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] {q : ℕ} {δ : ℝ} {f : A ↪ V} {g : A ↪ W}
  {Ω : EuclideanSpace ℂ (V → Fin q)} {ψ : EuclideanSpace ℂ (W → Fin q)}

open scoped ComplexOrder

theorem Matches.trans {U : Type} [Fintype U] [DecidableEq U] {e : A ↪ U}
    {χ : EuclideanSpace ℂ (U → Fin q)} {η : ℝ}
    (h : Matches f g Ω ψ δ) (h' : Matches g e ψ χ η) : Matches f e Ω χ (δ + η) := by
  intro M hM
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h M hM) (h' M hM))

/-- A low-entropy physical marginal can be replaced by a pure state
on exactly those spins, retaining every symmetry of the marginal. -/
theorem pure_replacement (g : A ↪ W) (hψ : ‖ψ‖ = 1) {b : ℝ}
    (hs : regionEntropy ψ (Finset.univ.map g)ᶜ ≤ b) (hb : b < Real.log 2) :
    let e := windowConfigEquiv (X := Qudits W q) g
    let ρ := (regionState ψ (Finset.univ.map g)).submatrix e e
    ∃ u : EuclideanSpace ℂ (A → Fin q), ‖u‖ = 1 ∧
      Matches g (Function.Embedding.refl A) ψ u (2 * b) ∧
      ∀ M, Commute ρ M → Commute (vecMulVec u.ofLp (star u.ofLp)) M := by
  let e := windowConfigEquiv (X := Qudits W q) g
  let ρ := (regionState ψ (Finset.univ.map g)).submatrix e e
  have hp : ρ.PosSemidef := (regionState_posSemidef _ ψ).submatrix e
  have ht : ρ.trace = 1 := (trace_submatrix_equiv e _).trans (trace_regionState_eq_one hψ)
  rw [regionEntropy_compl] at hs
  have hl := (vonNeumannEntropy_submatrix_equiv e _ (regionState_isHermitian _ ψ)).trans_le hs
  obtain ⟨u, hu, herr, hc⟩ := pure_of_small_entropy hp ht hl hb
  refine ⟨u, hu, ?_, hc⟩
  intro M hM
  have he : trace ((ρ - vecMulVec u.ofLp (star u.ofLp)) * M) =
      ⟪ψ, toEuclideanLin (placeAlong (X := Qudits W q) g M) ψ⟫_ℂ -
        ⟪u, toEuclideanLin M u⟫_ℂ := by
    rw [sub_mul, trace_sub]
    exact congrArg₂ (· - ·) (trace_regionState_submatrix_mul e.symm ψ M)
      (trace_vecMulVec_star_mul u M)
  rw [placeAlong_refl, ← he]
  exact (norm_trace_mul_le_l2_opNorm_mul_traceNorm _ M).trans
    ((mul_le_of_le_one_left (traceNorm_nonneg _) hM).trans herr)

end TNLean.PEPS.TorusInformation
