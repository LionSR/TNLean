/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Fusion.PeriodicCoefficientCovariance
public import TNLean.MPS.MPDO.Coefficients.LengthIndependentCoefficients
import TNLean.MPS.MPDO.Coefficients.BlockedProductSpectrum
import TNLean.MPS.MPDO.RFP.ConsecutiveRings
import TNLean.MPS.MPDO.Vertical.VerticalCompression
import TNLean.MPS.MPDO.Vertical.VerticalCanonicalForm
import QICLean.Algebra.Polynomial.TailPowerSumUniqueness
import TNLean.MPS.Operator.PairAlphabet
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorTPGauge

/-!
# Fusion when physical blocking adds a pure state

In the setting of arXiv:1606.00608, Theorem 4.14, suppose that the
positive-length vertical periodic vectors are unchanged by grouping two horizontal sites.
The multiplicity identity of Appendix C.4 then holds even at power zero,
by uniqueness of nonzero power sums. Every input sector occurs in some
product, so the identity forces a unique splitting for each output label.

## References

* Cirac, Pérez-García, Schuch and Verstraete, arXiv:1606.00608v4, Theorem 4.14 and Appendix D.
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix MPTensor MPSTensor

namespace MPOTensor

variable {d D : ℕ} {M : MPOTensor d D}

namespace BNTFusionTensorClause

/-- If the indicated product has no active output, every contraction
of its two letters vanishes. -/
theorem zero_contraction (H : BNTFusionTensorClause M)
    {a b : Fin H.labelCount} (hz : ∀ c, H.chi.dim a b c = 0)
    (x y : Fin (H.bondDim a)) (u v : Fin (H.bondDim b)) (i j : Fin D) :
    ∑ k, H.tensor a (i, k) x y * H.tensor b (k, j) u v = 0 := by
  have hi : IsEmpty ((c : Fin H.labelCount) ×
      (Fin (H.chi.dim a b c) × Fin (H.bondDim c))) :=
    ⟨fun x ↦ Nat.not_lt_of_ge (hz x.1).le ((Nat.zero_le _).trans_lt x.2.1.isLt)⟩
  have h := congrFun₂ (H.fusionReconstruction a b i j)
    (finProdFinEquiv (x, u)) (finProdFinEquiv (y, v))
  simpa [mulTensor, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply] using h

private theorem product_of_trace (H : BNTFusionTensorClause M)
    (a b : Fin H.labelCount) (x y : Fin (H.bondDim a)) (u v : Fin (H.bondDim b))
    (hn : ∑ i, ∑ k, H.tensor a (i, k) x y * H.tensor b (k, i) u v ≠ 0) :
    ∃ c, 0 < H.chi.dim a b c := by
  by_contra! hz
  exact hn (Finset.sum_eq_zero fun i _ ↦
    H.zero_contraction (fun c ↦ Nat.eq_zero_of_le_zero (hz c)) x y u v i i)

/-- Every label has a partner detected by a nonzero trace pairing.
The proof uses the first-site slices of the two-site ring. -/
theorem exists_trace_pair (H : BNTFusionTensorClause M) (hC : M.IsCanonicalForm)
    (hr : IsRFPViaTS M) (a : Fin H.labelCount) :
    ∃ b, ∃ x y : Fin (H.bondDim a), ∃ u v : Fin (H.bondDim b),
      ∑ i, ∑ k, H.tensor a (i, k) x y * H.tensor b (k, i) u v ≠ 0 := by
  by_contra hz
  obtain ⟨W, -, -, hW⟩ := H.exists_sectors
  have hright (x y : Fin (H.bondDim a)) :
      ∑ i, ∑ k, H.tensor a (i, k) x y • verticalTensor M (k, i) = 0 := by
    simp_rw [hW, Finset.smul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro p _
    have hb : ∑ i, ∑ k, H.tensor a (i, k) x y • H.tensor p.1 (k, i) = 0 := by
      ext u v
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      exact not_ne_iff.mp fun hn ↦ hz ⟨p.1, x, y, u, v, hn⟩
    let F := compressLM (W p) (W p)ᴴ
    have h := congrArg F (congrArg (fun X ↦ H.weight p.1 p.2 • X) hb)
    simp only [smul_zero, map_zero, Finset.smul_sum, map_sum, map_smul, smul_comm (H.weight _ _),
      F, compressLM_apply] at h
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using h
  obtain ⟨V, z, hpos, hV⟩ := H.isVerticalCompression_tensor a
  obtain ⟨v, hv⟩ := (H.isBasisOfNormalTensors.blocks_normal a).exists_apply_ne_zero
  apply smul_ne_zero hpos.ne' hv
  rw [← hV]
  apply hr.map_verticalTensor_congr_of_fixed_length hC one_pos (F := compressLM Vᴴ V) (G := 0)
    _ v
  intro σ τ
  have hslice : firstSiteSlice M σ τ = ∑ i, ∑ k, M (σ 0, τ 0) k i • verticalTensor M (i, k) := by
    ext x y
    simp only [firstSiteSlice, mpo_cons_cons, List.ofFn_succ, List.ofFn_zero,
      evalWord_cons, evalWord_nil, Matrix.mul_one, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, verticalTensor,
      smul_eq_mul, mul_comm]
  rw [hslice]
  simp only [map_sum, map_smul, LinearMap.zero_apply, compressLM_apply, hV]
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
    mul_zero, Finset.sum_const_zero]
  have h := congrFun₂ (hright x y) (σ 0) (τ 0)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, verticalTensor,
    Matrix.zero_apply] at h
  simp_rw [mul_left_comm (M _ _ _) z, mul_comm (M _ _ _), ← Finset.mul_sum, h, mul_zero]

/-- No label has a zero row or column in the product table. -/
theorem exists_product (H : BNTFusionTensorClause M) (hC : M.IsCanonicalForm)
    (hr : IsRFPViaTS M) (a : Fin H.labelCount) :
    ∃ b, (∃ c, 0 < H.chi.dim a b c) ∧ (∃ c, 0 < H.chi.dim b a c) := by
  obtain ⟨b, x, y, u, v, hn⟩ := H.exists_trace_pair hC hr a
  refine ⟨b, H.product_of_trace _ _ x y u v hn, H.product_of_trace _ _ u v x y ?_⟩
  rw [Finset.sum_comm]
  simpa only [mul_comm] using hn

/-- The full multiset identity for a flat insertion of rank `m` and
nonzero eigenvalue `p`. All hypotheses concern strictly positive heights. -/
theorem fused_weights (H : BNTFusionTensorClause M) {m : ℕ} {p : ℂ} (hn : p ≠ 0)
    (hs : ∀ L, 0 < L → ∀ σ : Fin L → Fin D × Fin D,
      mpv (verticalTensor (M.blockOp 2)) σ = m * p ^ L * mpv (verticalTensor M) σ)
    (c : Fin H.labelCount) :
    Finset.univ.val.map (fun x : (a : Fin H.labelCount) × (b : Fin H.labelCount) ×
        Fin (H.multiplicity a) × Fin (H.multiplicity b) × Fin (H.chi.dim a b c) ↦
      H.weight x.1 x.2.2.1 * H.weight x.2.1 x.2.2.2.1 * H.chi.entry x.1 x.2.1 c x.2.2.2.2) =
    Finset.univ.val.map (fun x : Fin m × Fin (H.multiplicity c) ↦ p * H.weight c x.2) := by
  have hp : ∀ L, 0 < L → ∀ a b, mpo (H.tensor a) L * mpo (H.tensor b) L =
      ∑ k, H.chi.tracePowerCoeff a b k L • mpo (H.tensor k) L :=
    H.toBNTAlgebraTensorClause.algebraClause.sameLengthProduct
  obtain ⟨L₀, hli⟩ := H.isBasisOfNormalTensors.eventually_li
  refine Multiset.eq_of_notMem_zero_of_forall_sum_map_pow_eq ?_ ?_ ⟨L₀ + 1, ?_⟩
  · rintro h
    obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp h
    exact (mul_pos (mul_pos (H.weight_pos _ _) (H.weight_pos _ _)) (H.chi_pos _ _ _ _)).ne' hx
  · rintro h
    obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp h
    exact mul_ne_zero hn (H.weight_pos _ _).ne' hx
  · intro L hL
    simp only [Multiset.map_map, Function.comp_def]
    change H.productCoeff H.chi L c = ∑ x : Fin m × Fin (H.multiplicity c), (p * H.weight c x.2) ^ L
    rw [Fintype.sum_prod_type]
    simp only [mul_pow p, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc]
    change H.productCoeff H.chi L c = ↑m * p ^ L * ∑ q, H.weight c q ^ L
    refine (hli L (by omega)).eq_coords_of_eq
      (g := fun k ↦ ↑m * p ^ L * ∑ q, H.weight k q ^ L) (f := H.productCoeff H.chi L) ?_ c
    refine PiLp.ext fun σ ↦ ?_
    have h := H.mpv_verticalTensor_blockOp_two hp (by omega : 0 < L) σ
    rw [hs L (by omega) σ, H.mpv_verticalTensor (by omega), Finset.mul_sum] at h
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, mpvState_apply, smul_eq_mul,
      mul_assoc] using h.symm

/-- Comparing multiplicities at power zero counts the active copies,
including all positive fusion roots. -/
theorem multiplicity_eq_sum (H : BNTFusionTensorClause M)
    (hs : SameMPV₂Pos (verticalTensor (M.blockOp 2)) (verticalTensor M)) (c : Fin H.labelCount) :
    ∑ a, ∑ b, H.multiplicity a * H.multiplicity b * H.chi.dim a b c = H.multiplicity c := by
  have h := H.fused_weights (m := 1) (p := 1) one_ne_zero (by
    intro L hL σ
    simpa only [Nat.cast_one, one_pow, one_mul] using hs L hL σ) c
  simpa [Fintype.card_sigma, ← Nat.mul_assoc] using congrArg Multiset.card h

private theorem count_splittings {ι : Type} [Fintype ι] (m : ι → ℕ) (k : ι → ι → ι → ℕ)
    (hp : ∀ a, 0 < m a) (hr : ∀ a, ∃ b c, 0 < k a b c)
    (hm : ∀ c, ∑ a, ∑ b, m a * m b * k a b c = m c) (c : ι) :
    ∑ a, ∑ b, k a b c = 1 := by
  let R (a : ι) := ∑ b, ∑ c, m b * k a b c
  have hr' (a : ι) : 1 ≤ R a := by
    obtain ⟨b, z, h⟩ := hr a
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨b, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨z, Finset.mem_univ _, Nat.mul_pos (hp b) h⟩⟩
  have he : ∑ a, m a = ∑ a, m a * R a := by
    calc
      _ = ∑ c, ∑ a, ∑ b, m a * m b * k a b c := Finset.sum_congr rfl fun i _ ↦ (hm i).symm
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        simp only [R, Finset.mul_sum, Nat.mul_assoc]
  have hR (a) : R a = 1 := by
    have hh := (Finset.sum_eq_sum_iff_of_le
      (f := m) (g := fun i ↦ m i * R i)
      (fun i _ ↦ Nat.le_mul_of_pos_right (m i) (hr' i))).mp he a (Finset.mem_univ _)
    exact Nat.eq_of_mul_eq_mul_left (hp a) (by rw [← hh, Nat.mul_one])
  let K (z : ι) := ∑ a, ∑ b, k a b z
  have hk (z : ι) : 1 ≤ K z := by
    by_contra! hn
    have he : K z = 0 := by omega
    simp only [K, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _),
      Finset.mem_univ, forall_true_left] at he
    exact (hp z).ne (by simpa [he] using hm z)
  have ht : ∑ z, K z ≤ ∑ _ : ι, 1 := by
    unfold K
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [Finset.sum_comm, ← hR a]
    exact Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun z _ ↦
      Nat.le_mul_of_pos_left _ (hp b)
  have hle : ∀ z ∈ (Finset.univ : Finset ι), 1 ≤ K z := fun z _ ↦ hk z
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp (le_antisymm
    (Finset.sum_le_sum hle) ht) c (Finset.mem_univ _)).symm

/-- There is exactly one input pair and one fusion root at each output. -/
theorem unique_splitting (H : BNTFusionTensorClause M) (hC : M.IsCanonicalForm)
    (hr : IsRFPViaTS M) (hs : SameMPV₂Pos (verticalTensor (M.blockOp 2)) (verticalTensor M))
    (c : Fin H.labelCount) : ∑ a, ∑ b, H.chi.dim a b c = 1 :=
  count_splittings H.multiplicity H.chi.dim H.multiplicity_pos
    (fun a ↦ by obtain ⟨b, hb, -⟩ := H.exists_product hC hr a; exact ⟨b, hb⟩)
    (H.multiplicity_eq_sum hs) c

/-- All sector-trace-weighted fusion roots equal one. -/
theorem splittingChi_eq_one (H : BNTFusionTensorClause M) (hC : M.IsCanonicalForm)
    (hr : IsRFPViaTS M) (hs : SameMPV₂Pos (verticalTensor (M.blockOp 2)) (verticalTensor M))
    (a b c : Fin H.labelCount) (j : Fin (H.chi.dim a b c)) :
    (H.chi.rescale H.sectorTrace).entry a b c j = 1 := by
  let ι := (p : Fin H.labelCount) × (q : Fin H.labelCount) × Fin (H.chi.dim p q c)
  let f (x : ι) := (H.chi.rescale H.sectorTrace).entry x.1 x.2.1 c x.2.2
  have hc : Fintype.card ι = 1 := by
    simpa [ι, Fintype.card_sigma] using H.unique_splitting hC hr hs c
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hc.le
  change f ⟨a, b, j⟩ = 1
  rw [← Fintype.sum_subsingleton f ⟨a, b, j⟩]
  simp only [ι, f, Fintype.sum_sigma]
  exact H.toBNTAlgebraTensorClause.splittingChi_sum c

end BNTFusionTensorClause

end MPOTensor
