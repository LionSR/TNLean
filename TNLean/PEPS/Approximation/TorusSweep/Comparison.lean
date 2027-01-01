/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Matrices
public import TNLean.PEPS.Approximation.TorusSweep.Readout

/-!
# From a split filter to full trace distance

Only a lower bound away from the selected sector is required.
The bra and ket can have large total energy. The small-energy
regions overlap enough to move the filter between them.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.TorusSweep

variable {V ι : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {A : ι → Matrix (Config X) (Config X) ℂ} {J U : Finset V}
  {x y z u : EuclideanSpace ℂ (Config X)}
  {P O M : Matrix (Config X) (Config X) ℂ} {l : List ι}
  {S T : Finset ι} {d t : ℕ} {η ε δ γ β r μ : ℝ}

open TorusCover ManyBody.GlobalMarkov

variable [Fintype ι] {f : ι → ℕ} {b g : ℕ}

private theorem matrix_apply (M : Matrix (Config X) (Config X) ℂ)
    (x : EuclideanSpace ℂ (Config X)) :
    toEuclideanCLM (𝕜 := ℂ) M x = toEuclideanLin M x := rfl

theorem Bridge.agrees (h : Bridge (actions A) S x y z ε δ)
    (h₀ : ∀ i, 0 ≤ A i) (h₁ : ∀ i, A i ≤ 1)
    (hs : ∀ i ∈ S, A i ∈ supportedOperators X U)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1)
    (hc : Controls (actions A) (toEuclideanCLM (𝕜 := ℂ) P) γ β)
    (hg : 0 < γ) (hp : IsStarProjection P) (hu : RepresentsOn J P u 0)
    (hd : Disjoint J U) (hr : 0 < r)
    (hw : r + 2 * δ + Real.sqrt ((ε + β) / γ) ≤ ‖⟪x, y⟫_ℂ‖) :
    AgreesOn J u y
      ((4 * (Real.sqrt ((ε + β) / γ) + δ) +
        Real.sqrt (2 * regionMutualInformation y J U)) / r ^ 2) := by
  obtain ⟨p, hsp, he⟩ := h.localized_projection hc hg
  rw [← checks_action h₁, matrix_apply, matrix_apply] at he
  have hw' := h.survives hc hg hx hw
  rw [matrix_apply] at hw'
  exact sector_agrees (M := checks A p) hp hu hy h.norm hr hw' hd
    (checks_support (fun i hi ↦ hs i (hsp i hi))) (checks_norm h₀ h₁ p) he

/-- **Comparison from a nonzero transition.** The first two errors
come from the gap test and the local budgets. The third is the cost
of conditioning away from the tested marginal. -/
theorem marginal (h₀ : ∀ i, 0 ≤ A i) (h₁ : ∀ i, A i ≤ 1)
    (hd : Degree (actions A) d) (hf : RangeBound (actions A) f g)
    (ht : 0 < t) (hb : Bands f b (2 * t * (d + 1) * g) S T)
    (hs : ∀ i ∈ S, A i ∈ supportedOperators X U)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1)
    (he : budget (actions A) S x ≤ η) (he' : budget (actions A) T y ≤ η)
    (hc : Controls (actions A) (toEuclideanCLM (𝕜 := ℂ) P) γ β)
    (hg : 0 < γ) (hp : IsStarProjection P) (hu : RepresentsOn J P u 0)
    (hj : Disjoint J U) (hr : 0 < r)
    (hw : r + 2 * Real.sqrt (2 * t * η) +
      Real.sqrt ((((d : ℝ) + 1) ^ 2 / t + β) / γ) ≤ ‖⟪x, y⟫_ℂ‖) :
    traceNorm (regionState u J - regionState y J) ≤
      (4 * (Real.sqrt ((((d : ℝ) + 1) ^ 2 / t + β) / γ) + Real.sqrt (2 * t * η)) +
        Real.sqrt (2 * regionMutualInformation y J U)) / r ^ 2 := by
  obtain ⟨z, hz⟩ := bridge (effects_of_matrices h₀ h₁) hd hf ht hb hx hy.le he he'
  exact (hz.agrees h₀ h₁ hs hx hy hc hg hp hu hj hr hw).trace_norm

end TNLean.PEPS.TorusSweep
