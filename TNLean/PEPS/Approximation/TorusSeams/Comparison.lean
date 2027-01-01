/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusInformation.Extraction
public import QICLean.ManyBody.Sites.NearbyUnitary
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Two uses of a marginal estimate

Full trace norm controls the vector error of a unitary on the
complement. For a pair of regions with matching individual states,
mutual information controls the full trace norm on the union.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {x y : EuclideanSpace ℂ (V → Fin q)} {A B D E S : Finset V} {δ μ : ℝ}

theorem traceNorm_submatrix {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (M N : Matrix ι ι ℂ) :
    traceNorm (M.submatrix e e - N.submatrix e e) = traceNorm (M - N) :=
  traceNorm_reindex e.symm e.symm (M - N)

/-- Uhlmann's theorem on the complement of a set of tested spins. -/
theorem correct [NeZero q] (h : traceNorm (regionState x A - regionState y A) ≤ δ) :
    ∃ U ∈ unitaryGroup (V → Fin q) ℂ, U ∈ supportedOperators (Qudits V q) Aᶜ ∧
      ‖toEuclideanLin U x - y‖ ≤ √δ := by
  have he : ∀ Z ∈ supportedOperators (Qudits V q) A, ‖Z‖ ≤ 1 →
      ‖⟪x, toEuclideanLin Z x⟫_ℂ - ⟪y, toEuclideanLin Z y⟫_ℂ‖ ≤ δ := by
    intro Z hZ hn
    obtain ⟨K, rfl⟩ := exists_eq_place_of_mem_supportedOperators hZ
    rw [norm_place] at hn
    rw [inner_place, inner_place, ← trace_sub, ← sub_mul]
    exact (norm_trace_mul_le_l2_opNorm_mul_traceNorm _ K).trans
      ((mul_le_of_le_one_left (traceNorm_nonneg _) hn).trans h)
  obtain ⟨U, hu, hs, hd⟩ := exists_supported_unitary_norm_sub_sq_le he
  exact ⟨U, hu, hs, Real.le_sqrt_of_sq_le hd⟩

/-- Compare both joint marginals to the same product. -/
theorem compare_pair (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hd : Disjoint A E)
    (ha : regionState x A = regionState y A) (he : regionState x E = regionState y E) :
    traceNorm (regionState x (A ∪ E) - regionState y (A ∪ E)) ≤
      √(2 * regionMutualInformation x A E) + √(2 * regionMutualInformation y A E) := by
  have h₁ := Real.le_sqrt_of_sq_le (Tips.productError_sq hx hd)
  have h₂ := Real.le_sqrt_of_sq_le (Tips.productError_sq hy hd)
  unfold Tips.productError at h₁ h₂
  rw [ha, he] at h₁
  rw [traceNorm_sub_comm] at h₂
  exact (traceNorm_submatrix (regionUnionEquiv (β := Qudits V q) hd).symm _ _).symm.trans_le
    ((traceNorm_sub_le _ _ _).trans (add_le_add h₁ h₂))

end TNLean.PEPS.TorusSeams
