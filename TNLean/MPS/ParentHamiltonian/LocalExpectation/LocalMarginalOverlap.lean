/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Norm.SchattenNorm
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Sites.RegionState
import QICLean.Analysis.TraceNorm.TraceDistance
import QICLean.Spectral.Eigenvalue.GlobalGap

/-!
# Local reduced states determine a gapped ground state

If a unit vector has nearly the same reduced states as the unique ground state of a gapped local
Hamiltonian, on the supports of the terms, then the two vectors are close up to a phase. This is
the argument in Pérez-García, Verstraete, Wolf and Cirac, arXiv:quant-ph/0608197, lines 1650--1668,
which explains why matrix product states that reproduce the local properties of a ground state also
approximate the state.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder ComplexOrder
open Matrix

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- **Close local reduced states imply a large global overlap.** Let `H` be a sum of terms
`0 ≤ K i ≤ 1` on the regions `T i`, gapped with gap `Δ` above a unique ground state `Ω`. If the
reduced states of a unit vector `ψ` and of `Ω` on every region have trace-norm distance at most
`δ`, then `‖Ω - ζ ψ‖² ≤ N δ / Δ` for a phase `ζ`, where `N` is the number of terms.

Source: arXiv:quant-ph/0608197, lines 1650--1668. The source gives neither the normalization
`0 ≤ K i ≤ 1` nor the phase.

**Local fix (normalization and phase):** see `docs/paper-gaps/pgvwc07_printed_statements.tex`. -/
theorem exists_norm_sub_smul_sq_le_of_traceNorm_regionState_sub_le {ι : Type*} [Fintype ι]
    (T : ι → Finset V) (K : ∀ i, Matrix (RegionConfig X (T i)) (RegionConfig X (T i)) ℂ)
    (hK : ∀ i, 0 ≤ K i) (hK1 : ∀ i, K i ≤ 1) {E₀ Δ δ : ℝ} (hΔ : 0 < Δ)
    {Ω ψ : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1) (hψ : ‖ψ‖ = 1)
    (hgap : IsGapped (∑ i, place (T i) (K i)) E₀ Δ)
    (hspan : groundSpace (∑ i, place (T i) (K i)) E₀ = Submodule.span ℂ {Ω})
    (hδ : ∀ i, traceNorm (regionState ψ (T i) - regionState Ω (T i)) ≤ δ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖Ω - ζ • ψ‖ ^ 2 ≤ Fintype.card ι * δ / Δ := by
  set H := ∑ i, place (T i) (K i)
  have hH : H.IsHermitian := isSelfAdjoint_sum _ fun i _ ↦
    isHermitian_place (nonneg_iff_posSemidef.mp (hK i)).isHermitian
  have hE (φ : EuclideanSpace ℂ (Config X)) :
      (⟪φ, toEuclideanLin H φ⟫_ℂ).re = ∑ i, (K i * regionState φ (T i)).trace.re := by
    simp only [H, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum, inner_place,
      trace_mul_comm (K _)]
  have hexc : (⟪ψ, toEuclideanLin H ψ⟫_ℂ).re - E₀ ≤ Fintype.card ι * (δ / 2) := by
    have hE₀ : (⟪Ω, toEuclideanLin H Ω⟫_ℂ).re = E₀ := by
      rw [mem_groundSpace_iff.mp (hspan ▸ Submodule.mem_span_singleton_self Ω),
        inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]; simp
    rw [← hE₀, hE, hE, ← Finset.sum_sub_distrib, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ ?_
    refine (re_trace_mul_sub_le_traceDistance (regionState_isHermitian _ _)
      (regionState_isHermitian _ _) ?_ (hK i) (hK1 i)).trans ?_
    · rw [trace_regionState_eq_one hψ, trace_regionState_eq_one hΩ]
    · rw [traceDistance_eq_traceNorm]; linarith [hδ i]
  have hg := (PosSemidef.gap_le (Ω := Ω) (hgap.posSemidef_sub_smul_one hH hΩ hspan) ψ)
  rw [hψ] at hg
  obtain ⟨ζ, hζ, hz⟩ := Complex.exists_norm_eq_mul_self ⟪Ω, ψ⟫_ℂ
  have h1 : ‖⟪Ω, ψ⟫_ℂ‖ ≤ 1 := by simpa [hΩ, hψ] using norm_inner_le_norm (𝕜 := ℂ) Ω ψ
  refine ⟨ζ, hζ, ?_⟩
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, ← hz, norm_smul, hζ, hΩ, hψ, le_div_iff₀ hΔ]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  nlinarith [mul_nonneg hΔ.le (mul_nonneg (norm_nonneg ⟪Ω, ψ⟫_ℂ) (sub_nonneg.2 h1))]

end ManyBody
