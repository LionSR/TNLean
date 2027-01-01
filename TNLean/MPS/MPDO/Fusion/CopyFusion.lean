/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Fusion.PureInsertion
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.CanonicalForm.VerticalForm.Purity
import TNLean.MPS.MPDO.Vertical.VerticalCanonicalForm

/-!
# Pure insertion forces the copy algebra

Associativity and a unique splitting at each output force all products
of distinct sectors to vanish. Each sector occurs once, and after
weighting it by its multiplicity trace its periodic operator is idempotent.
The weight is at least one by asymptotic normality. With the weight
convention of arXiv:1606.00608, Section 2.3, even the original coefficients
of Theorem 4.14(ii) are the copy table.

## References

* Cirac, Pérez-García, Schuch and Verstraete, arXiv:1606.00608v4, Theorem 4.14 and Appendix D.
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix MPTensor MPSTensor

namespace MPOTensor

variable {d D : ℕ} {M : MPOTensor d D}

namespace BNTFusionTensorClause

private theorem copy_of_assoc {ι : Type} [Fintype ι] (z : ι → ι → ι → ℂ)
    (has : ∀ a b c e, ∑ i, z a b i * z i c e = ∑ i, z b c i * z a i e)
    (hn : ∀ a, ∃ b, (∃ e, z a b e ≠ 0) ∧ (∃ e, z b a e ≠ 0))
    (hu : ∀ {a b x y e}, z a b e ≠ 0 → z x y e ≠ 0 → a = x ∧ b = y)
    {a b c} (h : z a b c ≠ 0) : a = c ∧ b = c := by
  classical
  obtain ⟨t, ⟨e, he⟩, ⟨f, hf⟩⟩ := hn c
  constructor
  · by_contra hne
    apply mul_ne_zero h he
    have hs := has a b t e
    rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _) (fun i _ hi ↦
      mul_eq_zero_of_right _ (by by_contra h'; exact hi (hu h' he).1))] at hs
    rw [hs]
    exact Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _
      (by by_contra h'; exact hne (hu h' he).1)
  · by_contra hne
    apply mul_ne_zero h hf
    have hs := has t a b f
    conv_rhs at hs =>
      rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _) (fun i _ hi ↦
        mul_eq_zero_of_right _ (by by_contra h'; exact hi (hu h' hf).2))]
    rw [← hs]
    exact Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _
      (by by_contra h'; exact hne (hu h' hf).2)

variable (H : BNTFusionTensorClause M) (hC : M.IsCanonicalForm) (hr : IsRFPViaTS M)
  (hs : SameMPV₂Pos (verticalTensor (M.blockOp 2)) (verticalTensor M))

include hC hr hs

private theorem copy_support {a b c : Fin H.labelCount}
    (hp : 0 < H.chi.dim a b c) : a = c ∧ b = c := by
  obtain ⟨L₀, hli⟩ := H.toBNTAlgebraTensorClause.exists_linearIndependentAt
  let z := H.toBNTAlgebraTensorClause.coeffs.coeff (L₀ + 1)
  have he (i j k) : z i j k ≠ 0 ↔ 0 < H.chi.dim i j k := by
    change H.chi.tracePowerCoeff i j k (L₀ + 1) ≠ 0 ↔ _
    constructor
    · contrapose!
      intro hz
      have : IsEmpty (Fin (H.chi.dim i j k)) :=
        ⟨fun x ↦ Nat.not_lt_of_ge hz ((Nat.zero_le _).trans_lt x.isLt)⟩
      simp [DiagonalChiFamily.tracePowerCoeff]
    · intro hd
      exact (Finset.sum_pos (fun q _ ↦ pow_pos (H.chi_pos i j k q) (L₀ + 1))
        ⟨⟨0, hd⟩, Finset.mem_univ _⟩).ne'
  refine copy_of_assoc z (H.toBNTAlgebraTensorClause.algebraClause.sameLengthProduct
    |>.coeff_assoc_of_linearIndependentAt (Nat.succ_pos L₀) (hli _ (Nat.lt_succ_self _)))
    (fun i ↦ ?_) ?_ ((he a b c).mpr hp)
  · simp_rw [he]
    exact H.exists_product hC hr i
  · intro i j x y e h₁ h₂
    let ι := (p : Fin H.labelCount) × (q : Fin H.labelCount) × Fin (H.chi.dim p q e)
    have hc : Fintype.card ι = 1 := by
      simpa [ι, Fintype.card_sigma] using H.unique_splitting hC hr hs e
    have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hc.le
    have hx := Subsingleton.elim (α := ι) ⟨i, j, ⟨0, (he _ _ _).mp h₁⟩⟩
      ⟨x, y, ⟨0, (he _ _ _).mp h₂⟩⟩
    exact ⟨congrArg (fun r ↦ r.1) hx, congrArg (fun r ↦ r.2.1) hx⟩

/-- The only nonempty fusion spectra are the singleton diagonal ones. -/
theorem chi_dim_copy (a b c : Fin H.labelCount) :
    H.chi.dim a b c = if a = c ∧ b = c then 1 else 0 := by
  have hz (i j) (h : ¬(i = c ∧ j = c)) : H.chi.dim i j c = 0 :=
    Nat.eq_zero_of_not_pos fun hp ↦ h (H.copy_support hC hr hs hp)
  split
  · next hh =>
      obtain ⟨ha, hb⟩ := hh
      subst c b
      have h := H.unique_splitting hC hr hs a
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun i _ hi ↦
        Finset.sum_eq_zero fun j _ ↦ hz i j fun hij ↦ hi hij.1),
        Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun j _ hj ↦
          hz a j fun hij ↦ hj hij.2)] at h
      exact h
  · next hh => exact hz _ _ hh

/-- All active vertical multiplicity spaces are one dimensional. -/
theorem multiplicity_one (c : Fin H.labelCount) : H.multiplicity c = 1 := by
  have h : H.multiplicity c * H.multiplicity c = H.multiplicity c := by
    simpa [H.chi_dim_copy hC hr hs, ite_and] using H.multiplicity_eq_sum hs c
  exact Nat.eq_of_mul_eq_mul_left (H.multiplicity_pos c) (by rw [h, Nat.mul_one])

/-- The sector-weighted coefficients are the copy table at every height. -/
theorem weighted_copy (L : ℕ) (a b c : Fin H.labelCount) :
    (H.toBNTAlgebraTensorClause.coeffs.rescale H.sectorTrace).coeff L a b c =
      if a = c ∧ b = c then 1 else 0 := by
  change ((BNTLabelCoefficientFamily.ofChi H.chi).rescale H.sectorTrace).coeff L a b c = _
  rw [← BNTLabelCoefficientFamily.ofChi_rescale]
  change (H.chi.rescale H.sectorTrace).tracePowerCoeff a b c L = _
  rw [DiagonalChiFamily.tracePowerCoeff_eq_dim_of_forall_entry_eq_one
    (H.splittingChi_eq_one hC hr hs), DiagonalChiFamily.rescale_dim, H.chi_dim_copy hC hr hs]
  split <;> simp

/-- The unweighted vertical operator satisfies a scaled idempotence law. -/
theorem mpo_eq_smul_square (a : Fin H.labelCount) {L : ℕ} (hL : 0 < L) :
    mpo (H.tensor a) L = H.sectorTrace a ^ L • (mpo (H.tensor a) L * mpo (H.tensor a) L) := by
  have hp : mpo (H.tensor a) L * mpo (H.tensor a) L =
      ∑ c, (BNTLabelCoefficientFamily.ofChi H.chi).coeff L a a c • mpo (H.tensor c) L :=
    H.toBNTAlgebraTensorClause.algebraClause.sameLengthProduct L hL a a
  have hc (c : Fin H.labelCount) :
      H.sectorTrace a ^ L * (BNTLabelCoefficientFamily.ofChi H.chi).coeff L a a c =
        if a = c then 1 else 0 := by
    have hh := H.weighted_copy hC hr hs L a a c
    change (H.sectorTrace a * H.sectorTrace a / H.sectorTrace c) ^ L *
      (BNTLabelCoefficientFamily.ofChi H.chi).coeff L a a c = _ at hh
    simp only [and_self] at hh
    split
    · next ha =>
        subst c
        simpa only [mul_div_cancel_right₀ _ (H.sectorTrace_pos _).ne', ite_true] using hh
    · next ha =>
        rw [ite_eq_right ha] at hh
        have hn (i) := (H.sectorTrace_pos i).ne'
        rw [(mul_eq_zero.mp hh).resolve_left (pow_ne_zero L
          (div_ne_zero (mul_ne_zero (hn a) (hn a)) (hn c))), mul_zero]
  rw [hp, Finset.smul_sum]
  simp_rw [smul_smul]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun i _ hi ↦ by
    rw [hc, ite_eq_right (Ne.symm hi), zero_smul]), hc, ite_eq_left rfl, one_smul]

open Filter Topology
open scoped Matrix.Norms.Frobenius

/-- A normal tensor whose scaled periodic operators are idempotent cannot
have a decaying scale, since its Frobenius norms converge to one. -/
theorem one_le_norm_sectorTrace (a : Fin H.labelCount) : 1 ≤ ‖H.sectorTrace a‖ := by
  have ht := (H.isBasisOfNormalTensors.blocks_normal a).selfOverlap_tendsto_one
  have hn : Tendsto (fun L ↦ ‖mpo (H.tensor a) L‖) atTop (𝓝 1) := by
    have h := ((Complex.continuous_re.tendsto _).comp ht).sqrt
    simpa only [Function.comp_def, mpvOverlap_self_re_eq_frobenius_norm_sq,
      Real.sqrt_sq (norm_nonneg _), Complex.one_re, Real.sqrt_one] using h
  by_contra! hlt
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt
  have he : (1 : ℝ) ≤ 0 * (1 * 1) := by
    refine le_of_tendsto_of_tendsto hn (hz.mul (hn.mul hn)) ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    change ‖mpo (H.tensor a) L‖ ≤ ‖H.sectorTrace a‖ ^ L *
      (‖mpo (H.tensor a) L‖ * ‖mpo (H.tensor a) L‖)
    calc
      _ = ‖H.sectorTrace a ^ L • (mpo (H.tensor a) L * mpo (H.tensor a) L)‖ :=
        congrArg norm (H.mpo_eq_smul_square hC hr hs a hL)
      _ ≤ _ := by
        rw [norm_smul, norm_pow]
        exact mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (by positivity)
  norm_num at he

end BNTFusionTensorClause

namespace BNTAlgebraTensorClause

/-- The copy table and the multiplicity bounds hold for *every* algebra
presentation. The local fusion clause is derived from the RFP theorem. -/
theorem copy_of_vertical_equality (K : BNTAlgebraTensorClause M)
    (hC : M.IsCanonicalForm) (hM : IsMPDO M)
    (hs : SameMPV₂Pos (verticalTensor (M.blockOp 2)) (verticalTensor M)) :
    (∀ a, K.multiplicity a = 1 ∧ 1 ≤ ‖K.sectorTrace a‖) ∧
      ∀ L, 0 < L → ∀ a b c, (K.coeffs.rescale K.sectorTrace).coeff L a b c =
        if a = c ∧ b = c then 1 else 0 := by
  have hr := HasBNTAlgebraTensorClause.isRFPViaTS ⟨K⟩ hC hM
  obtain ⟨D₂⟩ := verticalCF_of_canonicalForm (isCanonicalForm_blockOp hC 2 two_pos)
    (hM.blockOp 2 two_pos)
  obtain ⟨A, C, hA⟩ := K
  obtain ⟨P, hP⟩ := (hr.matched A D₂).exists_bntFusionTensorClause hC hM
  subst A
  refine ⟨fun a ↦ ⟨P.multiplicity_one hC hr hs a, P.one_le_norm_sectorTrace hC hr hs a⟩,
    fun L hL a b c ↦ ?_⟩
  change (P.sectorTrace a * P.sectorTrace b / P.sectorTrace c) ^ L * C.coeff L a b c = _
  rw [P.coeff_eq_of_algebraClause hA hL]
  exact P.weighted_copy hC hr hs L a b c

/-- With the bound of Section 2.3 (line 246) on the vertical weights,
the *unscaled* coefficients of Theorem 4.14 are the copy table. -/
theorem coeff_copy_of_vertical_equality (K : BNTAlgebraTensorClause M)
    (hC : M.IsCanonicalForm) (hM : IsMPDO M)
    (hs : SameMPV₂Pos (verticalTensor (M.blockOp 2)) (verticalTensor M))
    (hw : ∀ a q, ‖K.weight a q‖ ≤ 1)
    {L : ℕ} (hL : 0 < L) (a b c : Fin K.labelCount) :
    K.coeffs.coeff L a b c = if a = c ∧ b = c then 1 else 0 := by
  obtain ⟨hm, hc⟩ := K.copy_of_vertical_equality hC hM hs
  have he (i : Fin K.labelCount) : K.sectorTrace i = 1 := by
    have hb : ‖K.sectorTrace i‖ ≤ 1 := by
      refine (norm_sum_le _ (K.weight i)).trans ?_
      simpa [(hm i).1] using Finset.sum_le_card_nsmul Finset.univ
        (fun q ↦ ‖K.weight i q‖) 1 (fun q _ ↦ hw i q)
    have h := le_antisymm hb (hm i).2
    obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp (K.sectorTrace_pos i).le
    have hh : (K.sectorTrace i).re = 1 := by
      rw [← Complex.norm_of_nonneg hr, show ((K.sectorTrace i).re : ℂ) = K.sectorTrace i from
        Complex.ext rfl hi, h]
    exact Complex.ext hh hi.symm
  simpa only [BNTLabelCoefficientFamily.rescale_coeff, he, one_mul, div_one, one_pow]
    using hc L hL a b c

end BNTAlgebraTensorClause

end MPOTensor
