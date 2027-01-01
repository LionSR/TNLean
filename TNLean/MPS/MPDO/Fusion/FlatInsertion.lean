/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Fusion.PureInsertion
public import TNLean.MPS.MPDO.Fusion.VerticalInsertion
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TNLean.MPS.MPDO.Vertical.VerticalCanonicalForm
import QICLean.Algebra.Matrix.MatrixRankBaseChange

/-!
# Rigidity for an insertion uniform on its support

Allow a mixed horizontal insertion. If its nonzero eigenvalues coincide,
all within-sector weights coincide, and the vertical product table is
integer after one fixed change of scale. The key point is that every
input label occurs twice along a nonvanishing three-letter product.
This is a consequence of the nonzero trace pairing and the local fusion
equation of arXiv:1606.00608, Theorem 4.14(iii).

## References

* Cirac, Pérez-García, Schuch and Verstraete, arXiv:1606.00608v4, Theorem 4.14 and Appendix D.
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix MPTensor

namespace MPOTensor.BNTFusionTensorClause

variable {d D : ℕ} {M : MPOTensor d D}

private theorem triple_zero (H : BNTFusionTensorClause M)
    {a b : Fin H.labelCount}
    (hz : ∀ c, 0 < H.chi.dim a b c → ∀ e, H.chi.dim c a e = 0)
    (x y : Fin (H.bondDim a)) (u v : Fin (H.bondDim b)) (i j : Fin D) :
    ∑ k, (∑ l, H.tensor a (i, l) x y * H.tensor b (l, k) u v) * H.tensor a (k, j) x y = 0 := by
  let f := H.fusionCoisometry a b
  have he (k) : ∑ l, H.tensor a (i, l) x y * H.tensor b (l, k) u v =
      (fᴴ * Matrix.blockDiagonal' (fun c ↦ H.chi.matrix a b c ⊗ₖ H.tensor c (i, k)) * f)
        (finProdFinEquiv (x, u)) (finProdFinEquiv (y, v)) := by
    rw [← H.fusionReconstruction]
    simp [mulTensor, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  simp_rw [he, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ⟨c, s, p⟩ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ⟨c', t, q⟩ _ ↦ ?_
  by_cases h : c' = c
  · subst c'
    simp only [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply]
    have hh := H.zero_contraction (hz c ((Nat.zero_le _).trans_lt s.isLt)) q p x y i j
    simp_rw [mul_right_comm _ (f _ _)]
    rw [← Finset.sum_mul]
    simp only [mul_assoc, ← Finset.mul_sum, hh, mul_zero, zero_mul]
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ h]

/-- Each label occurs as both first and third input of a nonzero product. -/
theorem exists_return (H : BNTFusionTensorClause M) (hC : M.IsCanonicalForm)
    (hr : IsRFPViaTS M) (a : Fin H.labelCount) :
    ∃ b c e, 0 < H.chi.dim a b c ∧ 0 < H.chi.dim c a e := by
  obtain ⟨b, x, y, u, v, ht⟩ := H.exists_trace_pair hC hr a
  let X := Matrix.of fun i j ↦ H.tensor a (i, j) x y
  let Y := Matrix.of fun i j ↦ H.tensor b (i, j) u v
  by_contra! hz
  have he : X * Y * X = 0 := by
    ext i j
    simpa only [X, Y, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply] using
      H.triple_zero (a := a) (b := b)
        (fun c hc e ↦ Nat.eq_zero_of_le_zero (hz b c e hc)) x y u v i j
  have hn : IsNilpotent (X * Y) := ⟨2, by rw [sq, ← Matrix.mul_assoc, he, Matrix.zero_mul]⟩
  exact ht (isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent hn))

variable (H : BNTFusionTensorClause M) {m : ℕ} {p : ℂ} (hn : p ≠ 0)
  (hs : ∀ L, 0 < L → ∀ σ : Fin L → Fin D × Fin D,
    mpv (verticalTensor (M.blockOp 2)) σ = m * p ^ L * mpv (verticalTensor M) σ)

include hn hs

private theorem weight_product {a b c : Fin H.labelCount} (k : Fin (H.chi.dim a b c))
    (i : Fin (H.multiplicity a)) (j : Fin (H.multiplicity b)) :
    ∃ q, H.weight a i * H.weight b j * H.chi.entry a b c k = p * H.weight c q := by
  have he := H.fused_weights hn hs c
  have h := Multiset.mem_map_of_mem (fun x : (a : Fin H.labelCount) × (b : Fin H.labelCount) ×
        Fin (H.multiplicity a) × Fin (H.multiplicity b) × Fin (H.chi.dim a b c) ↦
      H.weight x.1 x.2.2.1 * H.weight x.2.1 x.2.2.2.1 * H.chi.entry x.1 x.2.1 c x.2.2.2.2)
    (show ⟨a, b, i, j, k⟩ ∈ Finset.univ.val from Finset.mem_univ _)
  rw [he] at h
  obtain ⟨q, _, hq⟩ := Multiset.mem_map.mp h
  exact ⟨q.2, hq.symm⟩

variable (hC : M.IsCanonicalForm) (hr : IsRFPViaTS M)

include hC hr

/-- All copies in any one vertical sector have the same weight.
The finite set of weight ratios is closed under squaring. -/
theorem weight_eq_of_flat (a : Fin H.labelCount) (i j : Fin (H.multiplicity a)) :
    H.weight a i = H.weight a j := by
  let ι := (b : Fin H.labelCount) × Fin (H.multiplicity b) × Fin (H.multiplicity b)
  let R (x : ι) := ‖H.weight x.1 x.2.1 / H.weight x.1 x.2.2‖
  have hne (b q) := (H.weight_pos b q).ne'
  have hsq (x : ι) : ∃ y, R y = R x ^ 2 := by
    obtain ⟨d, i, j⟩ := x
    obtain ⟨b, c, e, h₁, h₂⟩ := H.exists_return hC hr d
    let k : Fin (H.chi.dim d b c) := ⟨0, h₁⟩
    let l : Fin (H.chi.dim c d e) := ⟨0, h₂⟩
    let t : Fin (H.multiplicity b) := ⟨0, H.multiplicity_pos b⟩
    have he (q) : ∃ r, H.weight e r =
        H.weight d q ^ 2 * (H.weight b t * H.chi.entry d b c k * H.chi.entry c d e l / p ^ 2) := by
      obtain ⟨u, hu⟩ := H.weight_product hn hs k q t
      obtain ⟨r, hr⟩ := H.weight_product hn hs l u q
      refine ⟨r, ?_⟩
      have hi := (eq_div_iff hn).mpr ((mul_comm _ _).trans hu.symm)
      have hj := (eq_div_iff hn).mpr ((mul_comm _ _).trans hr.symm)
      rw [hj, hi]
      ring
    obtain ⟨v, hv⟩ := he i
    obtain ⟨w, hw⟩ := he j
    refine ⟨⟨e, v, w⟩, ?_⟩
    dsimp only [R]
    rw [hv, hw, mul_div_mul_right _ _ (div_ne_zero (mul_ne_zero
      (mul_ne_zero (hne b t) (H.chi_pos _ _ _ k).ne') (H.chi_pos _ _ _ l).ne')
        (pow_ne_zero 2 hn)), ← div_pow, norm_pow]
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ R
    ⟨⟨a, i, j⟩, Finset.mem_univ _⟩
  obtain ⟨y, hy⟩ := hsq x
  have hm : R x ≤ 1 := by
    have h := hx y (Finset.mem_univ _)
    rw [hy] at h
    nlinarith
  have hle (s t) : (H.weight a s).re ≤ (H.weight a t).re := by
    have h := (hx ⟨a, s, t⟩ (Finset.mem_univ _)).trans hm
    dsimp only [R] at h
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hne a t))] at h
    have hr' (q) : ‖H.weight a q‖ = (H.weight a q).re := by
      obtain ⟨hp, hi⟩ := Complex.pos_iff.mp (H.weight_pos a q)
      exact (congrArg norm (Complex.ext (z := H.weight a q)
        (w := ↑(H.weight a q).re) rfl hi.symm)).trans (Complex.norm_of_nonneg hp.le)
    rwa [hr', hr'] at h
  exact Complex.ext (le_antisymm (hle i j) (hle j i))
    ((Complex.pos_iff.mp (H.weight_pos a i)).2.symm.trans
      (Complex.pos_iff.mp (H.weight_pos a j)).2)

/-- A fixed, explicitly geometric rescaling sends every fusion root to one. -/
theorem rescale_flat :
    ∃ s : Fin H.labelCount → ℂ, (∀ a, s a ≠ 0) ∧
      ∀ a b c, ∀ j : Fin (H.chi.dim a b c), (H.chi.rescale s).entry a b c j = 1 := by
  let i (a) : Fin (H.multiplicity a) := ⟨0, H.multiplicity_pos a⟩
  have hw (a) := (H.weight_pos a (i a)).ne'
  refine ⟨fun a ↦ H.weight a (i a) / p, fun a ↦ div_ne_zero (hw a) hn, ?_⟩
  intro a b c j
  obtain ⟨q, hq⟩ := H.weight_product hn hs j (i a) (i b)
  rw [H.weight_eq_of_flat hn hs hC hr c q (i c)] at hq
  rw [DiagonalChiFamily.rescale_entry]
  field_simp [hw c, hn]
  linear_combination hq

end MPOTensor.BNTFusionTensorClause


namespace MPOTensor

/-- An insertion proportional to a projection makes the whole coefficient
table integer at every positive height after a single fixed rescaling.
This includes nontrivial degeneracy of the radial transfer. -/
theorem BNTAlgebraTensorClause.integer_rescale_of_flat_insertion
    {d D : ℕ} {M : MPOTensor d D} (K : BNTAlgebraTensorClause M)
    (hC : M.IsCanonicalForm) (hM : IsMPDO M)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hU : Uᴴ * U = 1) {p : ℂ} (hp : p ≠ 0) (hP : P * P = P)
    (hi : ∀ X, U * physClose2 M X * Uᴴ = physClose1 M X ⊗ₖ (p • P)) :
    ∃ s : Fin K.labelCount → ℂ, (∀ a, s a ≠ 0) ∧
      ∀ a b c, ∃ k : ℕ, ∀ L, 0 < L → (K.coeffs.rescale s).coeff L a b c = k := by
  have hs (L) (hL : 0 < L) (σ : Fin L → Fin D × Fin D) :
      mpv (verticalTensor (M.blockOp 2)) σ = P.rank * p ^ L * mpv (verticalTensor M) σ := by
    rw [mpv_verticalTensor_blockOp_two_of_insertion hU hi, smul_pow,
      IsIdempotentElem.pow_eq hP hL.ne', Matrix.trace_smul, Matrix.trace_eq_rank_of_idempotent _ hP,
      smul_eq_mul, mul_comm (p ^ L)]
  have hr := HasBNTAlgebraTensorClause.isRFPViaTS ⟨K⟩ hC hM
  obtain ⟨D₂⟩ := verticalCF_of_canonicalForm (isCanonicalForm_blockOp hC 2 two_pos)
    (hM.blockOp 2 two_pos)
  obtain ⟨A, C, hA⟩ := K
  obtain ⟨H, he⟩ := (hr.matched A D₂).exists_bntFusionTensorClause hC hM
  subst A
  obtain ⟨s, hn, hw⟩ := H.rescale_flat hp hs hC hr
  refine ⟨s, hn, fun a b c ↦ ⟨H.chi.dim a b c, fun L hL ↦ ?_⟩⟩
  change (C.rescale s).coeff L a b c = _
  rw [BNTLabelCoefficientFamily.rescale_coeff, H.coeff_eq_of_algebraClause hA hL,
    ← BNTLabelCoefficientFamily.rescale_coeff, ← BNTLabelCoefficientFamily.ofChi_rescale]
  exact DiagonalChiFamily.tracePowerCoeff_eq_dim_of_forall_entry_eq_one hw _ _ _ _

end MPOTensor
