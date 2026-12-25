/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.DensityOperator.PureAreaLaw
public import TNLean.MPS.Tensor.GroundSpace.GroundSpace

/-!
# The support of the reduced states of an injective matrix product state

The reduced state of `L` consecutive sites of a periodic matrix product state is supported on the
space `𝒮_L` of all contractions of `L` tensors with a boundary matrix. If the products of the
tensors on the other sites span all matrices, the support is the whole space `𝒮_L`.

## References

* Schuch, Cirac and Pérez-García, arXiv:1001.3807, lines 644–679.
-/

public section

open Matrix
open scoped ComplexOrder

namespace MPSTensor

variable {d D : ℕ}

private theorem schmidtMat_mulVec (A : MPSTensor d D) (N L : ℕ) (hL : L ≤ N)
    (w : (Fin (N - L) → Fin d) → ℂ) :
    schmidtMat A N L hL *ᵥ w =
      groundSpaceMap A L (∑ τ, w τ • Kraus.evalWord A (List.ofFn τ)) := by
  ext σ
  simp only [groundSpaceMap_apply, Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul,
    smul_eq_mul, mulVec, dotProduct, schmidtMat, MPTensor.mpv, MPTensor.coeff, ofFn_blockReindex,
    Kraus.evalWord_append, mul_comm (w _)]

/-- **The reduced states of an injective matrix product state have full rank on `𝒮_L`**: if the
products of `N - L` tensors span all matrices, the range of the reduced state of `L` of the `N`
sites is the space of all contractions of `L` tensors with a boundary matrix. Source:
arXiv:1001.3807, lines 657–679. -/
theorem range_reducedPureBlockState (A : MPSTensor d D) {N L : ℕ} (hL : L ≤ N)
    (hA : Kraus.IsNBlkInjective A (N - L)) :
    (mulVecLin (reducedPureBlockState A N L hL)).range = groundSpace A L := by
  set W := schmidtMat A N L hL with hW
  have hWrange : (mulVecLin W).range = groundSpace A L := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      exact ⟨_, (schmidtMat_mulVec A N L hL w).symm⟩
    · rintro _ ⟨X, rfl⟩
      have hX : X ∈ Submodule.span ℂ (Set.range fun τ : Fin (N - L) → Fin d ↦
          Kraus.evalWord A (List.ofFn τ)) := by
        rw [hA.span_eq_top]; trivial
      obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hX
      exact ⟨w, schmidtMat_mulVec A N L hL w⟩
  have hgram : (mulVecLin (W * Wᴴ)).range = (mulVecLin W).range := by
    refine Submodule.eq_of_le_of_finrank_eq ?_
      (by rw [finrank_range_mulVecLin, finrank_range_mulVecLin, rank_self_mul_conjTranspose])
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  rw [reducedPureBlockState_eq_gram, ← hW, ← hWrange, ← hgram]
  by_cases h0 : (pureState A N).trace = 0
  · have hv : (MPTensor.mpv A : (Fin N → Fin d) → ℂ) = 0 := by
      rwa [pureState, trace_vecMulVec, dotProduct_self_star_eq_zero] at h0
    have hW0 : W = 0 := by
      ext u w
      exact congrFun hv _
    simp [hW0]
  · have hs (c : ℂ) (M : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
        mulVecLin (c • M) = c • mulVecLin M := LinearMap.ext fun v ↦ smul_mulVec c M v
    rw [hs]
    exact LinearMap.range_smul _ _ (inv_ne_zero h0)

/-- The reduced state of `L` of the `N` sites of an injective matrix product state has the support
`𝒮_L` for every `L < N`. Source: arXiv:1001.3807, lines 657–679. -/
theorem range_reducedPureBlockState_of_isInjective (A : MPSTensor d D) (hA : Kraus.IsInjective A)
    {N L : ℕ} (hL : L < N) :
    (mulVecLin (reducedPureBlockState A N L hL.le)).range = groundSpace A L :=
  range_reducedPureBlockState A hL.le (Kraus.isNBlkInjective_of_le zero_lt_one
    (Kraus.isNBlkInjective_one_of_isInjective hA) (by omega))

end MPSTensor
