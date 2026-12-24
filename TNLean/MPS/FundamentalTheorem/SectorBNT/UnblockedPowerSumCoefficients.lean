/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNT.Separation
import QICLean.Algebra.Polynomial.TailPowerSumUniqueness
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.FundamentalTheorem.Periodic.PhaseClassGrouping
import TNLean.MPS.FundamentalTheorem.Periodic.Proportional
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import QICLean.Analysis.Order.ComplexPhasePositivity

/-!
# Power-sum structure of length-dependent coefficients, without blocking

Suppose that the periodic vectors of a tensor lie, at every positive length, in the span of the
periodic vectors of a finite family of pairwise inequivalent normal tensors. Then the coefficients
of the expansion are the power sums of finite multisets of nonzero weights, at every positive
length and without blocking, and any other coefficients agree with them at all large lengths.

In a matrix product operator algebra closed at the level of the trace, the structure constants
attached to a chain of length `L` need not be independent of `L`. Cirac, Perez-Garcia, Schuch and
Verstraete ask in arXiv:1606.00608, Section 4.5, lines 995--1010, whether renormalization fixed
points with genuinely length-dependent structure constants exist; the theorem gives the form that
such constants must have.

The proof decomposes the tensor into periodic blocks, grouped into non-repeated representatives. By
linear independence at the large common multiples of the periods, every representative is related to
one of the normal tensors by a gauge and a scalar, and the weights are collected along this
relation.

Source: `Notes/OpenProblemsTN/followup/asymmetric_mpoa/sections/t1_unblocked.tex`
("Power-sum coefficients without blocking").

## Main result

* `MPSTensor.exists_unblocked_powerSum_coeff_unique`: existence of the power-sum expansion at every
  positive length, the bound `∑ γ, n γ * DM γ ≤ DB`, agreement of any other coefficients with it at
  all large lengths, and uniqueness of the weight multisets.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace MPSTensor

/-- **Power-sum coefficients without blocking** (`t1_unblocked.tex`, Theorem `moa-t1:theorem`).

If the periodic vectors of `B` lie, at every positive length, in the span of the periodic vectors of
a finite family of pairwise inequivalent normal tensors `M γ`, then there are finitely many nonzero
weights `μ γ k` for each `γ` whose power sums are the coefficients of an expansion of the periodic
vectors of `B` at *every* positive length. Their number satisfies `∑ γ, n γ * DM γ ≤ DB`. From some
length on, the coefficients of every expansion of `B` in the `M γ` equal these power sums. Hence any
finite families of nonzero weights whose power sums give an expansion at all large lengths have, for
each `γ`, the same multiset of weights. -/
theorem exists_unblocked_powerSum_coeff_unique {β : Type*} [Finite β]
    {DB : ℕ} (B : MPTensor β (Fin DB)) {Γ : Type*} [Fintype Γ] {DM : Γ → ℕ}
    (M : ∀ γ, MPTensor β (Fin (DM γ)))
    (hM : ∀ γ, Kraus.IsNormal (M γ)) (hD : ∀ γ, 0 < DM γ)
    (hdistinct : BlocksNotGaugePhaseEquiv M)
    (hspan : ∀ N : ℕ, 0 < N → ∃ c : Γ → ℂ, ∀ σ : Fin N → β,
      mpv B σ = ∑ γ, c γ * mpv (M γ) σ) :
    ∃ (n : Γ → ℕ) (μ : ∀ γ, Fin (n γ) → ℂ),
      (∀ γ k, μ γ k ≠ 0) ∧
      (∀ L : ℕ, 0 < L → ∀ σ : Fin L → β,
        mpv B σ = ∑ γ, (∑ k, (μ γ k) ^ L) * mpv (M γ) σ) ∧
      (∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L, L₀ ≤ L → ∀ c : Γ → ℂ,
        (∀ σ : Fin L → β, mpv B σ = ∑ γ, c γ * mpv (M γ) σ) →
        ∀ γ, c γ = ∑ k, (μ γ k) ^ L) ∧
      ∑ γ, n γ * DM γ ≤ DB ∧
      ∀ (n' : Γ → ℕ) (μ' : ∀ γ, Fin (n' γ) → ℂ), (∀ γ k, μ' γ k ≠ 0) →
        (∃ L₁ : ℕ, ∀ L, L₁ ≤ L → ∀ σ : Fin L → β,
          mpv B σ = ∑ γ, (∑ k, (μ' γ k) ^ L) * mpv (M γ) σ) →
        ∀ γ, (↑(List.ofFn (μ' γ)) : Multiset ℂ) = ↑(List.ofFn (μ γ)) := by
  have : Fintype β := Fintype.ofFinite β
  classical
  have : ∀ γ, NeZero (DM γ) := fun γ ↦ ⟨(hD γ).ne'⟩
  obtain ⟨P, period, hPer, hNonRep, hDim, hSame⟩ := exists_periodic_sectorDecomposition B
  -- every periodic block of `B` is related to one of the normal tensors by a gauge and a scalar
  choose C τ hτ hG hCM hLC hC using
    fun γ ↦ exists_leftCanonical_normalTensor_scale_of_isNormal (hM γ)
  have hCdist : BlocksNotGaugePhaseEquiv C :=
    hdistinct.of_gaugePhaseEquiv fun γ ↦ (hG γ).gaugePhaseEquiv_of_smul (hτ γ)
  have hmatch := SectorDecomposition.exists_hetRepeatedBlocks_of_mpvState_eq_sum (B := C)
    (periodB := fun _ ↦ 1) (fun j ↦ (hPer j).isSpectrallyPeriodic)
    (fun γ ↦ ((IsPeriodic.one_iff_primitive (C γ)).2
      ⟨(hC γ).no_invariant_proj, hLC γ, (hC γ).primitive_transfer⟩).isSpectrallyPeriodic) hNonRep
    (fun γ δ hne ⟨hd, hr⟩ ↦ hCdist γ δ hne hd hr.toGaugePhaseEquiv)
    ((Filter.eventually_gt_atTop 0).mono fun N hN ↦ by
      obtain ⟨c, hc⟩ := hspan N hN
      refine ⟨fun γ ↦ c γ * (τ γ ^ N)⁻¹, PiLp.ext fun σ ↦ ?_⟩
      simp only [mpvState_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, ← hSame N hN σ, hc σ, hCM, mul_assoc,
        inv_mul_cancel_left₀ (pow_ne_zero N (hτ _))])
  choose f hf using hmatch
  choose ζ hζ hPC using fun j ↦ hetRepeatedBlocks_iff_exists_scalarGaugeEquiv.1 (hf j)
  -- the weights, one for each copy of a periodic block
  let w : (j : Fin P.basisCount) × Fin (P.copies j) → ℂ :=
    fun x ↦ P.weight x.1 x.2 * (ζ x.1 * τ (f x.1))
  let e (γ : Γ) := Fintype.equivFin {x : (j : Fin P.basisCount) × Fin (P.copies j) // f x.1 = γ}
  have hexp (L : ℕ) (hL : 0 < L) (σ : Fin L → β) :
      mpv B σ = ∑ γ, (∑ k, w ((e γ).symm k) ^ L) * mpv (M γ) σ := by
    have h : mpv B σ = ∑ x, w x ^ L * mpv (M (f x.1)) σ := by
      rw [hSame L hL σ, P.mpv_toTensor_eq_sum_sectors, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [(hPC j).mpv_eq σ, hCM]
      simp only [w, mul_pow, mul_assoc]
    rw [h, ← (Equiv.sigmaFiberEquiv fun x ↦ f x.1).sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finset.sum_mul, (e γ).symm.sum_comp fun x ↦ w x ^ L * mpv (M γ) σ]
    exact Finset.sum_congr rfl fun x _ ↦
      congrArg (fun δ ↦ w x.val ^ L * mpv (M δ) σ) x.property
  obtain ⟨N₀, hLI⟩ := exists_eventually_linearIndependent_of_isNormal M hM hdistinct
  have hrig (L : ℕ) (hL : N₀ + 1 ≤ L) (c : Γ → ℂ)
      (hc : ∀ σ : Fin L → β, mpv B σ = ∑ γ, c γ * mpv (M γ) σ) (γ : Γ) :
      c γ = ∑ k, w ((e γ).symm k) ^ L :=
    (hLI L hL).eq_coords_of_eq
      ((mpvState_eq_sum_of_decomp B M c hc).symm.trans
        (mpvState_eq_sum_of_decomp B M _ (hexp L (by omega)))) γ
  have hw (x) : w x ≠ 0 := mul_ne_zero (P.weight_ne_zero _ _)
    (mul_ne_zero (Complex.ne_zero_of_norm_eq_one (hζ _)) (hτ _))
  refine ⟨_, fun γ k ↦ w ((e γ).symm k), fun _ _ ↦ hw _, hexp, ⟨N₀ + 1, N₀.succ_pos, hrig⟩, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) hDim
    have h (γ : Γ) : Fintype.card {x : (j : Fin P.basisCount) × Fin (P.copies j) // f x.1 = γ} *
        DM γ = ∑ x : {x : (j : Fin P.basisCount) × Fin (P.copies j) // f x.1 = γ},
          DM (f x.val.1) := by
      simp [Finset.sum_congr rfl fun (x : {x : (j : Fin P.basisCount) × Fin (P.copies j) //
        f x.1 = γ}) _ ↦ congrArg DM x.property]
    rw [Finset.sum_congr rfl fun γ _ ↦ h γ, ← Fintype.sum_sigma', P.totalDim_eq_sum]
    refine ((Equiv.sigmaFiberEquiv fun x : (j : Fin P.basisCount) × Fin (P.copies j) ↦
      f x.1).sum_comp fun x ↦ DM (f x.1)).trans ?_
    simp [Fintype.sum_sigma, (hf _).dim_eq]
  · rintro n' μ' hμ' ⟨L₁, hL₁⟩ γ
    refine Multiset.eq_of_notMem_zero_of_forall_sum_map_pow_eq
      (by simpa [List.mem_ofFn'] using hμ' γ) (by simpa [List.mem_ofFn'] using fun k ↦ hw _)
      ⟨max (N₀ + 1) L₁, fun L hL ↦ ?_⟩
    simpa [List.map_ofFn, List.sum_ofFn, Function.comp_def] using
      hrig L ((le_max_left _ _).trans hL) _ (hL₁ L ((le_max_right _ _).trans hL)) γ

end MPSTensor
