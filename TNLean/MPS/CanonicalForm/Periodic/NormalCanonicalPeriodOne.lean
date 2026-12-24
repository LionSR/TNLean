/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Irreducible.Periodic
public import TNLean.MPS.Transfer.Scaling
public import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapNT
public import TNLean.MPS.CanonicalForm.BNT.Separation
public import TNLean.MPS.CanonicalForm.BNT.Basic

/-!
# Normal canonical forms as period-one irreducible forms

This file records the implication from normal canonical block hypotheses to
irreducible form in the period-one case.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] {r : ℕ} {dim : Fin r → ℕ}
variable {μ : Fin r → ℂ} {blocks : (k : Fin r) → MPTensor α (Fin (dim k))}

/-- Replace each nonzero complex normal-canonical weight by its positive real
modulus, as in the irreducible-form convention of arXiv:1708.00029, lines
252--261. -/
noncomputable def positiveRealWeights (μ : Fin r → ℂ) : Fin r → ℂ :=
  fun k => (‖μ k‖ : ℂ)

/-- Absorb the phase of each nonzero normal-canonical weight into its block.
With weights `positiveRealWeights μ`, these blocks generate the same MPV family
as the original weighted block tensor. -/
noncomputable def phaseNormalizedBlocks
    (μ : Fin r → ℂ) (blocks : (k : Fin r) → MPTensor α (Fin (dim k))) :
    (k : Fin r) → MPTensor α (Fin (dim k)) :=
  fun k i => (μ k / (‖μ k‖ : ℂ)) • blocks k i

omit [Fintype α] in
/-- Phase normalization does not change the MPV family represented by the
weighted block tensor.  The identity is
\[
  \mu_k^N V^{(N)}(A_k)
    = \|\mu_k\|^N V^{(N)}((\mu_k/\|\mu_k\|)A_k)
\]
for each block contribution. -/
theorem sameMPV_toTensorFromBlocks_phaseNormalized
    (hμ : ∀ k, μ k ≠ 0) :
    SameMPV
      (toTensorFromBlocks (α := α) (μ := μ) blocks)
      (toTensorFromBlocks (α := α) (μ := positiveRealWeights μ)
        (phaseNormalizedBlocks μ blocks)) := by
  intro N σ
  rw [mpv_toTensorFromBlocks_eq_sum, mpv_toTensorFromBlocks_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [positiveRealWeights]
  change μ k ^ N • (blocks k).mpv σ =
    (↑‖μ k‖ : ℂ) ^ N •
      mpv (fun i => (μ k / (‖μ k‖ : ℂ)) • blocks k i) σ
  rw [mpv_smul]
  have hnorm_ne : ((‖μ k‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (hμ k)
  have hphase : (‖μ k‖ : ℂ) * (μ k / (‖μ k‖ : ℂ)) = μ k := by
    field_simp [hnorm_ne]
  let t := mpv (blocks k) σ
  change μ k ^ N * t =
    (↑‖μ k‖ : ℂ) ^ N * ((μ k / (‖μ k‖ : ℂ)) ^ N * t)
  calc
    μ k ^ N * t =
        ((↑‖μ k‖ : ℂ) * (μ k / (‖μ k‖ : ℂ))) ^ N * t := by
      rw [hphase]
    _ = (↑‖μ k‖ : ℂ) ^ N * ((μ k / (‖μ k‖ : ℂ)) ^ N * t) := by
      rw [mul_pow, mul_assoc]

/-- A weighted family of irreducible, left-canonical, primitive blocks (normal blocks of a
canonical form) with nonzero weights gives an irreducible-form witness after
absorbing each block-weight phase into the corresponding block.

Source context: arXiv:1708.00029, lines 252--271. The paper writes the
irreducible-form weights as positive real numbers `μ_j > 0`. If the same
decomposition is first written with nonzero complex coefficients, replacing
`μ_j` by `‖μ_j‖` and `A_j` by `(μ_j / ‖μ_j‖) A_j` gives the paper's convention
without changing the represented MPV family. -/
noncomputable def toIsIrreducibleFormOfPhaseNormalized
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (blocks k))
    (hLeft : ∀ k, ∑ i : α, (blocks k i)ᴴ * blocks k i = 1)
    (hPrim : ∀ k,
      _root_.IsPrimitive (Kraus.mapLM (ι := α) (n := Fin (dim k)) (blocks k)))
    (hμ : ∀ k, μ k ≠ 0) :
    IsIrreducibleForm (toTensorFromBlocks (α := α) (μ := μ) blocks) where
  r := r
  dim := dim
  blocks := phaseNormalizedBlocks μ blocks
  μ := positiveRealWeights μ
  period := fun _ => 1
  periodic := by
    intro k
    have hPeriod : IsPeriodic 1 (blocks k) := by
      rw [IsPeriodic.one_iff_primitive]
      exact ⟨hIrr k, hLeft k, hPrim k⟩
    change IsPeriodic 1 (fun i => (μ k / (‖μ k‖ : ℂ)) • blocks k i)
    exact isPeriodic_smul_of_norm_one
      (phase_norm_one (hμ k)) (blocks k) hPeriod
  weight_pos := by
    intro k
    constructor
    · simpa [positiveRealWeights] using norm_pos_iff.mpr (hμ k)
    · simp [positiveRealWeights]
  sameMPV := sameMPV_toTensorFromBlocks_phaseNormalized hμ

/-- In the irreducible-form witness obtained by phase-normalizing a normal
canonical block family, every block period is `1`.

Source context: arXiv:1708.00029, lines 258--271. -/
theorem toIsIrreducibleFormOfPhaseNormalized_period_eq_one
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (blocks k))
    (hLeft : ∀ k, ∑ i : α, (blocks k i)ᴴ * blocks k i = 1)
    (hPrim : ∀ k,
      _root_.IsPrimitive (Kraus.mapLM (ι := α) (n := Fin (dim k)) (blocks k)))
    (hμ : ∀ k, μ k ≠ 0) :
    ∀ k : Fin r,
      (toIsIrreducibleFormOfPhaseNormalized
        (α := α) (μ := μ) (blocks := blocks) hIrr hLeft hPrim hμ).period k = 1 := by
  intro k
  rfl

end MPSTensor
