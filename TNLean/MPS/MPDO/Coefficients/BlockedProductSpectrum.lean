/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.VerticalForm.VerticalCF
public import TNLean.MPS.MPDO.Coefficients.DiagonalChiFamily
import QICLean.Algebra.Combinatorics.FinSumPermutation
import TNLean.MPS.Tensor.DirectSum.SectorDecomposition
import TNLean.MPS.Operator.PairAlphabet

/-!
# The multiplicities of the two-site vertical decomposition

Let `M_α`, with multiplicity matrices `μ_α`, be the normal tensors of a vertical canonical
decomposition of `M`, and suppose their operators multiply as
`O_L(M_α) O_L(M_β) = ∑ γ, tr(χ_{αβγ}^L) O_L(M_γ)` with positive diagonal matrices `χ_{αβγ}`. The
vertical tensor of two blocked sites generates the products of the operators of `M̃`, hence
`∑ γ, C_L(γ) O_L(M_γ)`, where `C_L(γ)` is the sum of the `L`-th powers of all the products
`μ_{α,q} μ_{β,r} χ_{αβγ,s}`.

Comparing with a vertical decomposition of the blocked tensor whose normal tensors generate the
vectors of the `M_γ` identifies the multiplicity matrices, by linear independence at large lengths
and comparison of power sums. In particular
`∑_{αβ} tr χ_{αβγ} tr μ_α tr μ_β` is the trace of the matched multiplicity matrix.

## Main results

* `CPSVVerticalDecomposition.mpv_verticalTensor_blockOp_two`: the expansion of the blocked
  vertical tensor.
* `CPSVVerticalDecomposition.productCoeff_of_matched`: the comparison of multiplicities.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, Theorem 4.14 and
  Appendix C.4, lines 2030--2064
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
open Filter MPTensor MPSTensor

noncomputable section

namespace MPOTensor

variable {d D : ℕ} {M : MPOTensor d D}

/-- The closed operators of the vertical tensor in terms of those of the normal tensors of a
vertical decomposition.

Source: arXiv:1606.00608, Appendix C.4, lines 2011--2018. -/
theorem CPSVVerticalDecomposition.mpo_verticalTensor (dec : CPSVVerticalDecomposition M) {L : ℕ}
    (hL : 0 < L) :
    mpo (verticalTensor M) L = ∑ k, (∑ q, dec.weight k q ^ L) • mpo (dec.tensor k) L := by
  ext σ τ
  simp only [← mpv_pair, dec.mpv_verticalTensor hL, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]

/-- The vertical tensor of two blocked sites and the stacked product of two copies of the vertical
tensor generate the same matrix product vectors: they differ by the enumeration of the pairs of
physical letters.

Source: arXiv:1606.00608, Appendix C.4, lines 2030--2037. -/
theorem sameMPV_verticalTensor_blockOp_two_mulTensor (M : MPOTensor d D) :
    SameMPV (verticalTensor (M.blockOp 2)) (mulTensor (verticalTensor M) (verticalTensor M)) := by
  let e : (Fin 2 → Fin d) ≃ Fin (d * d) := (finTwoArrowEquiv (Fin d)).trans finProdFinEquiv
  have hEval : ∀ w : List (Fin D × Fin D), Kraus.evalWord (verticalTensor (M.blockOp 2)) w =
      (Kraus.evalWord (mulTensor (verticalTensor M) (verticalTensor M)) w).submatrix e e := by
    intro w
    induction w with
    | nil =>
      ext x y
      simp [Kraus.evalWord, Matrix.one_apply]
    | cons a w ih =>
      rw [Kraus.evalWord_cons, Kraus.evalWord_cons, ih, verticalTensor_blockOp_two M a]
      exact Matrix.submatrix_mul_equiv _ _ e e e
  intro N σ
  simp only [mpv, coeff, hEval, Matrix.trace_submatrix_equiv]

namespace CPSVVerticalDecomposition

variable (D₁ : CPSVVerticalDecomposition M) (χ : DiagonalChiFamily (Fin D₁.labelCount))

/-- The sum of the `L`-th powers of the products `μ_{α,q} μ_{β,r} χ_{αβγ,s}` of the multiplicities
of a vertical decomposition and the structure constants of its normal tensors.

Source: arXiv:1606.00608, Appendix C.4, lines 2030--2042. -/
def productCoeff (L : ℕ) (γ : Fin D₁.labelCount) : ℂ :=
  ∑ x : (α : Fin D₁.labelCount) × (β : Fin D₁.labelCount) ×
      Fin (D₁.multiplicity α) × Fin (D₁.multiplicity β) × Fin (χ.dim α β γ),
    (D₁.weight x.1 x.2.2.1 * D₁.weight x.2.1 x.2.2.2.1 * χ.entry x.1 x.2.1 γ x.2.2.2.2) ^ L

theorem productCoeff_eq_sum (L : ℕ) (γ : Fin D₁.labelCount) :
    D₁.productCoeff χ L γ = ∑ α, ∑ β, χ.tracePowerCoeff α β γ L *
      ((∑ q, D₁.weight α q ^ L) * ∑ r, D₁.weight β r ^ L) := by
  simp only [productCoeff, Fintype.sum_sigma, Fintype.sum_prod_type, mul_pow,
    DiagonalChiFamily.tracePowerCoeff]
  refine Finset.sum_congr₂ fun α _ β _ ↦ ?_
  rw [mul_comm, Finset.sum_mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ (Finset.sum_mul_sum _ _ _ _).symm

variable {χ}

/-- The vertical tensor of two blocked sites generates the products of the closed operators of the
vertical tensor, which the product law of the normal tensors expands.

Source: arXiv:1606.00608, Appendix C.4, lines 2030--2037. -/
theorem mpv_verticalTensor_blockOp_two
    (hprod : ∀ L, 0 < L → ∀ α β, mpo (D₁.tensor α) L * mpo (D₁.tensor β) L =
      ∑ γ, χ.tracePowerCoeff α β γ L • mpo (D₁.tensor γ) L)
    {L : ℕ} (hL : 0 < L) (σ : Fin L → Fin D × Fin D) :
    mpv (verticalTensor (M.blockOp 2)) σ =
      ∑ γ, D₁.productCoeff χ L γ * mpv (D₁.tensor γ) σ := by
  have hsum : ∀ p : Fin D₁.labelCount → ℂ,
      (∑ α, p α • mpo (D₁.tensor α) L) * ∑ β, p β • mpo (D₁.tensor β) L =
        ∑ γ, (∑ α, ∑ β, χ.tracePowerCoeff α β γ L * (p α * p β)) • mpo (D₁.tensor γ) L := by
    intro p
    simp only [Finset.sum_mul_sum, Matrix.smul_mul, Matrix.mul_smul, hprod L hL, Finset.sum_smul,
      Finset.smul_sum, smul_smul]
    refine Eq.trans ?_ Finset.sum_comm.symm
    refine Finset.sum_congr rfl fun α _ ↦ Eq.trans ?_ Finset.sum_comm.symm
    refine Finset.sum_congr₂ fun β _ γ _ ↦ ?_
    congr 1
    ring
  have hmul : mpo (mulTensor (verticalTensor M) (verticalTensor M)) L =
      ∑ γ, D₁.productCoeff χ L γ • mpo (D₁.tensor γ) L := by
    simp only [mpo_mulTensor, D₁.mpo_verticalTensor hL, productCoeff_eq_sum]
    exact hsum fun k ↦ ∑ q, D₁.weight k q ^ L
  have h := congrFun₂ hmul (fun k ↦ (σ k).1) fun k ↦ (σ k).2
  rw [sameMPV_verticalTensor_blockOp_two_mulTensor M L σ]
  simpa only [← mpv_pair, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h

/-- **Comparison of multiplicities.** Let the normal tensors `B_k` of a vertical decomposition of
the blocked tensor generate the vectors of `M_{g k}`, with `g` injective. Then `C_1(g k) = tr ν_k`
for the multiplicity matrix `ν_k` of `B_k`, and `C_1(γ) = 0` for `γ` outside the range of `g`.

Source: arXiv:1606.00608, Appendix C.4, lines 2037--2064. -/
theorem productCoeff_of_matched (D₂ : CPSVVerticalDecomposition (M.blockOp 2))
    (hχ : χ.PosEntries)
    (hprod : ∀ L, 0 < L → ∀ α β, mpo (D₁.tensor α) L * mpo (D₁.tensor β) L =
      ∑ γ, χ.tracePowerCoeff α β γ L • mpo (D₁.tensor γ) L)
    {g : Fin D₂.labelCount → Fin D₁.labelCount} (hg : Function.Injective g)
    (hmpv : ∀ k, SameMPV (D₂.tensor k) (D₁.tensor (g k))) :
    (∀ k, D₁.productCoeff χ 1 (g k) = ∑ q, D₂.weight k q) ∧
      ∀ γ ∉ Set.range g, D₁.productCoeff χ 1 γ = 0 := by
  classical
  obtain ⟨L₀, hli⟩ := D₁.isBasisOfNormalTensors.eventually_li
  have hcoeff : ∀ L, L₀ + 1 ≤ L → ∀ γ, D₁.productCoeff χ L γ =
      ∑ k, if g k = γ then ∑ q, D₂.weight k q ^ L else 0 := by
    intro L hL
    refine (hli L (by omega)).eq_coords_of_eq ?_
    refine PiLp.ext fun σ ↦ ?_
    have h := D₁.mpv_verticalTensor_blockOp_two hprod (by omega : 0 < L) σ
    rw [D₂.mpv_verticalTensor (by omega)] at h
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, mpvState_apply, smul_eq_mul,
      ← h, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hmpv k L σ, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.sum_mul]
  have hne : ∀ γ, ∀ x : (α : Fin D₁.labelCount) × (β : Fin D₁.labelCount) ×
      Fin (D₁.multiplicity α) × Fin (D₁.multiplicity β) × Fin (χ.dim α β γ),
      0 < D₁.weight x.1 x.2.2.1 * D₁.weight x.2.1 x.2.2.2.1 * χ.entry x.1 x.2.1 γ x.2.2.2.2 :=
    fun γ x ↦ mul_pos (mul_pos (D₁.weight_pos _ _) (D₁.weight_pos _ _)) (hχ _ _ _ _)
  refine ⟨fun k ↦ ?_, fun γ hγ ↦ ?_⟩
  · have h := SectorWeightData.power_sums_eq_of_eventually_eq_hetero _
      (D₂.weight k) (fun x ↦ (hne (g k) x).ne') (fun q ↦ (D₂.weight_pos k q).ne')
      (M := L₀ + 1) (fun L hL ↦ by
        simpa [productCoeff, hg.eq_iff] using hcoeff L hL (g k)) 1
    simpa [productCoeff] using h
  · have h := SectorWeightData.power_sums_eq_of_eventually_eq_hetero _
      (fun q : Fin 0 ↦ (0 : ℂ)) (fun x ↦ (hne γ x).ne') (fun q ↦ q.elim0) (M := L₀ + 1)
      (fun L hL ↦ by
        simpa [productCoeff, fun k ↦ show g k ≠ γ from fun h ↦ hγ ⟨k, h⟩] using
          hcoeff L hL γ) 1
    simpa [productCoeff] using h

end CPSVVerticalDecomposition

end MPOTensor
