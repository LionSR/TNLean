/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import QICLean.Algebra.Cohomology.CocycleCohomology
public import QICLean.Algebra.Cohomology.ProjectiveRepresentation
public import QICLean.Algebra.Kronecker.PiKronecker
import QICLean.Algebra.Kronecker.PiKroneckerProducts
import QICLean.Spectral.Eigenvalue.KramersDegeneracy

/-!
# Kramers' theorem for spin chains and the trace of a projective commutator

* `Matrix.IsHermitian.two_le_finrank_eigenspace_of_timeReversal`: a Hamiltonian of finitely many
  spins that is invariant under time reversal `ψ ↦ (v₁ ⊗ ⋯ ⊗ v_N) ψ̄` has only degenerate
  eigenvalues if an odd number of the unitaries `v_k` is antisymmetric, the others being symmetric.
* `Matrix.IsHermitian.two_le_finrank_eigenspace_of_odd_spinHalf`: the case of an odd number of
  spins `1/2`, `v_k = σ_y`.
* `ProjectiveRepresentation.trace_commutator`: the trace of `X_g X_h X_g⁻¹ X_h⁻¹` is the dimension
  times the commutator phase.

## References

* arXiv:2011.12127, lines 1191 and 1218
-/

public section

open scoped Matrix

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- **Kramers' theorem for spins of arbitrary dimension.** Let the time reversal of the `k`-th
spin be `ψ ↦ v_k ψ̄` with `v_k` unitary and `v_kᵀ = ε_k v_k`, so that `ε_k = 1` for integer and
`ε_k = -1` for half-integer spin. If the total sign is `-1`, every eigenvalue of an invariant
Hamiltonian is degenerate. Source: arXiv:2011.12127, line 1218. -/
theorem Matrix.IsHermitian.two_le_finrank_eigenspace_of_timeReversal {κ : ν → Type*}
    [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    {H : Matrix ((k : ν) → κ k) ((k : ν) → κ k) ℂ} (hH : H.IsHermitian)
    {v : (k : ν) → Matrix (κ k) (κ k) ℂ} (hv : ∀ k, v k ∈ Matrix.unitaryGroup (κ k) ℂ)
    {ε : ν → ℂ} (hε : ∀ k, (v k)ᵀ = ε k • v k) (hodd : ∏ k, ε k = -1)
    (hT : ∀ ψ, H *ᵥ (Matrix.piKronecker v *ᵥ star ψ) = Matrix.piKronecker v *ᵥ star (H *ᵥ ψ))
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' H) μ) :
    2 ≤ Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' H) μ) := by
  have hunit := Matrix.piKronecker_mem_unitaryGroup hv
  refine hH.two_le_finrank_eigenspace_of_antisymmetric_isUnit
    (A := Matrix.piKronecker v) ?_ ?_ ?_ hμ
  · exact (Unitary.toUnits ⟨_, hunit⟩).isUnit
  · refine Matrix.mulVec_injective (funext fun ψ ↦ ?_)
    have h := hT (star ψ)
    rw [star_star, Matrix.star_mulVec, star_star, hH.eq] at h
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_transpose]
  · rw [Matrix.transpose_piKronecker]
    ext s t
    simp only [hε, Matrix.piKronecker_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib, hodd, Matrix.neg_apply, neg_mul, one_mul]

/-- **Kramers' theorem for an odd number of spins `1/2`.** If a Hamiltonian commutes with
`|ψ⟩ ↦ σ_y^{⊗N} |ψ̄⟩` and `N` is odd, all its eigenvalues are degenerate.
Source: arXiv:2011.12127, line 1218. -/
theorem Matrix.IsHermitian.two_le_finrank_eigenspace_of_odd_spinHalf (hodd : Odd (Fintype.card ν))
    {H : Matrix (ν → Fin 2) (ν → Fin 2) ℂ} (hH : H.IsHermitian)
    (hT : ∀ ψ, H *ᵥ (Matrix.piKronecker (fun _ : ν ↦ !![0, -Complex.I; Complex.I, 0]) *ᵥ star ψ) =
      Matrix.piKronecker (fun _ : ν ↦ !![0, -Complex.I; Complex.I, 0]) *ᵥ star (H *ᵥ ψ))
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' H) μ) :
    2 ≤ Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' H) μ) := by
  refine hH.two_le_finrank_eigenspace_of_timeReversal (fun _ ↦ ?_) (ε := fun _ ↦ -1)
    (fun _ ↦ ?_) (by simp [hodd.neg_one_pow]) hT hμ
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- **The commutator phase as a trace.** For commuting `g` and `h`,
`tr (X_g X_h X_g⁻¹ X_h⁻¹) = D · ω(g, h) ω(h, g)⁻¹`, where `D` is the dimension of the projective
representation `X`. Source: arXiv:2011.12127, line 1191. -/
theorem ProjectiveRepresentation.trace_commutator {G : Type} [Group G] {D : ℕ}
    {ω : ScalarCocycle G} (ρ : ProjectiveRepresentation (D := D) ω) {g h : G}
    (hgh : g * h = h * g) :
    (ρ.X g * ρ.X h * (ρ.X g)⁻¹ * (ρ.X h)⁻¹).val.trace = D * (ω.commPhase g h : ℂ) := by
  have h1 : (ρ.X g).val * (ρ.X h).val =
      (ω.commPhase g h : ℂ) • ((ρ.X h).val * (ρ.X g).val) := by
    rw [ρ.map_mul, ρ.map_mul, hgh, smul_smul, ScalarCocycle.commPhase, ← Units.val_mul,
      inv_mul_cancel_right]
  have h2 : (ρ.X g * ρ.X h * (ρ.X g)⁻¹ * (ρ.X h)⁻¹).val =
      (ω.commPhase g h : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    rw [mul_assoc, ← mul_inv_rev, Units.val_mul, Units.val_mul, h1, smul_mul_assoc,
      ← Units.val_mul, Units.mul_inv]
  rw [h2, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
