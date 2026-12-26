/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.RelativeGibbs
import TNLean.MPS.MPDO.RFP.ReferenceCoordinates
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import QICLean.Analysis.Support.Compression

/-!
# A dimension bound from recovery through a smaller system

A pair recoverable through a system of dimension `d` has at most
`d` distinct positive relative eigenvalues, even when the intermediate
reference is singular. See the one-site refinement in
`docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Steps 3 and 4.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder

namespace MPOTensor

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Count relative eigenvalues through any smaller system jointly
recovering the embedded pair. Neither full rank of the intermediate
reference nor recovery of other states is assumed. -/
theorem relativeCoefficients_card_le_of_recovery [Nonempty ι]
    {G X : Matrix ι ι ℂ} (hg : G.PosDef) (hx : X.PosSemidef)
    {V : Matrix α ι ℂ} (hv : Vᴴ * V = 1)
    {A : Matrix α α ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    {R : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix α α ℂ}
    (ha : IsChannel A) (hr : IsChannel R)
    (hg' : R (A (V * G * Vᴴ)) = V * G * Vᴴ)
    (hx' : R (A (V * X * Vᴴ)) = V * X * Vᴴ) :
    (relativeCoefficients G X).card ≤ d := by
  let C := A.comp (singleKrausMap V)
  have hc : IsChannel C := isChannel_comp (singleKrausMap_isChannel V hv) ha
  have hk := hc.map_posSemidef hg.posSemidef
  have hy := hc.map_posSemidef hx
  obtain ⟨m, W, _, hw, hw'⟩ := hk.isOrthogonalProjection_supportProj.exists_support_isometry
  have hK : (Wᴴ * C G * W).PosDef := by
    simpa only [conjTranspose_conjTranspose] using
      hk.compression_on_support_posDef (V := Wᴴ)
        (by rw [conjTranspose_conjTranspose, hw]) (by rw [conjTranspose_conjTranspose, hw'])
  have hY := hy.conjTranspose_mul_mul_same W
  have hG := hk.restore_of_supportProj_mul hk hk.supportProj_mul_self
    (V := W) (by rw [hw', hk.supportProj_mul_self])
  have hs : hg.posSemidef.supportProj * X = X := by
    rw [hg.supportProj_eq_one, Matrix.one_mul]
  have hX := hy.restore_of_supportProj_mul hk (hg.posSemidef.supportProj_mul_of_cpMap hs hc.cp)
    (V := W) (by rw [hw', hk.supportProj_mul_self])
  have hn : Nonempty (Fin m) := by
    by_contra! h
    have hu := hc.tp G
    rw [← hG] at hu
    have hz : W = 0 := by ext i j; exact isEmptyElim j
    rw [hz, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero] at hu
    exact hg.trace_pos.ne' hu.symm
  obtain ⟨A', ha', he⟩ := exists_isChannel_in_coordinates hv hw ha
  obtain ⟨R', hr', hf⟩ := exists_isChannel_in_coordinates hw hv hr
  have heq := IsWeightPreserving.relative_spectrum_eq hg hK ha' hr'
    (he _ _ hG.symm) (hf _ _ (by rw [hG]; exact hg'))
    (he _ _ hX.symm) (hf _ _ (by rw [hX]; exact hx'))
  have hs : relativeCoefficients G X = relativeCoefficients (Wᴴ * C G * W) (Wᴴ * C X * W) := by
    unfold relativeCoefficients
    congr 1
    ext z
    simp only [Set.Finite.mem_toFinset, heq]
  rw [hs]
  exact (relativeCoefficients_spec _ hY).1.trans (by
    simpa only [Fintype.card_fin] using IsIsometry.card_le W hw)

end MPOTensor
