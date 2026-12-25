/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Determinant.Basic
public import TNLean.MPS.Examples.AKLT.AKLT
public import TNLean.MPS.FundamentalTheorem.Refinement.Defs
import QICLean.Channel.Determinant.Composition
import QICLean.Channel.Determinant.PositiveExtremality
import TNLean.MPS.FundamentalTheorem.Refinement.DivisibleOfRefinable
import TNLean.MPS.Transfer.Primitivity.ImpliesStronglyIrreducible

/-!
# The AKLT chain cannot be fine-grained

The transfer channel of the AKLT tensor has eigenvalues `1, -1/3, -1/3, -1/3`, hence determinant
`-1/27`. The determinant of a Hermiticity-preserving map is real, so an even power of such a map has
nonnegative determinant. Thus the AKLT channel has no root of even order among channels, and the
AKLT chain is not the image under isometries of a chain with twice as many sites.

## References

* arXiv:2011.12127, `Papers/2011.12127/TN-Review-main.tex`, line 1048: there are quantum channels
  `T` for which there is no quantum channel `R` with `R² = T`.
-/

public section

open scoped Matrix
open ChannelDeterminant.Internal

namespace MPSTensor

/-- The determinant of the AKLT transfer channel is `-1/27`. -/
theorem channelDet_aklt : channelDet (Kraus.mapLM akltTensor) = -1 / 27 := by
  let b := (Matrix.stdBasis ℂ (Fin 2) (Fin 2)).reindex finProdFinEquiv
  have h : LinearMap.toMatrix b b (Kraus.mapLM akltTensor) =
      !![1 / 3, 0, 0, 2 / 3; 0, -1 / 3, 0, 0; 0, 0, -1 / 3, 0; 2 / 3, 0, 0, 1 / 3] := by
    ext i j
    obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [LinearMap.toMatrix_apply]
    simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Matrix.stdBasis_eq_single,
      Module.Basis.repr_reindex_apply, aklt_transferMap_apply]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [Matrix.stdBasis, finProdFinEquiv]
  rw [channelDet_eq_linearMap_det, ← LinearMap.det_toMatrix b, h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num

/-- The AKLT transfer channel is not an even power of a Hermiticity-preserving map. -/
theorem aklt_transferMap_ne_pow {F : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ)}
    (hF : ∀ X, F Xᴴ = (F X)ᴴ) {p : ℕ} (hp : Even p) : Kraus.mapLM akltTensor ≠ F ^ p := by
  intro h
  obtain ⟨k, rfl⟩ := hp
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp (by
    simpa only [Complex.star_def] using channelDet_star_eq_of_map_conjTranspose hF)
  have h1 := channelDet_aklt
  rw [h, channelDet_eq_linearMap_det, map_pow, ← channelDet_eq_linearMap_det, hr] at h1
  have h2 : r ^ (k + k) = -1 / 27 := by exact_mod_cast h1
  have h3 : 0 ≤ r ^ (k + k) := (Even.add_self k).pow_nonneg r
  linarith

/-- **A channel without a square root.** Source: arXiv:2011.12127, line 1048. -/
theorem not_isPDivisibleChannel_aklt {p : ℕ} (hp : Even p) :
    ¬ IsPDivisibleChannel (Kraus.mapLM akltTensor) p := fun ⟨_, hF, h⟩ =>
  aklt_transferMap_ne_pow hF.cp.isPositiveMap.map_conjTranspose hp h

private theorem isPeriodic_aklt : IsPeriodic 1 akltTensor :=
  (IsPeriodic.one_iff_primitive _).2 ⟨isIrreducibleFamily_of_isNormal _ aklt_isNormal,
    aklt_sum_conjTranspose_mul,
    isPrimitive_transferMap_of_isNormal _ aklt_sum_conjTranspose_mul aklt_isNormal⟩

/-- **The AKLT chain cannot be fine-grained.** For even `p` there are no tensor `A` and no isometry
`W : ℂ³ → (ℂ³)^{⊗ p}` such that the states of `A` on `p N` sites are the images under `W^{⊗ N}` of
the AKLT states on `N` sites. The bond dimension of `A` is arbitrary. -/
theorem not_isPRefinable_aklt {p : ℕ} (hp : Even p) (h0 : 0 < p) :
    ¬ IsPRefinable akltTensor p := fun h =>
  not_isPDivisibleChannel_aklt hp
    (isPDivisibleChannel_of_isPRefinable_of_isPeriodic _ isPeriodic_aklt h0 h)

end MPSTensor
