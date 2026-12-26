/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.OpenRank
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Norm.KroneckerOperatorNorm
import TNLean.MPS.FundamentalTheorem.Compression.MultiBlockTrace
import TNLean.MPS.Operator.PairAlphabet

/-!
# Tightness from the Hilbert–Schmidt norms

An operator tensor `C` has *vanishing density* if `d ^ (-L) ‖O_L(C)‖²` tends to zero in the
Hilbert–Schmidt norm. For an admissible tensor `C` the negligible vectors form an invariant
subspace, so either there are no nonzero ones or all vectors are negligible, and then `C` has
vanishing density. Multiplication by unitaries does not change the density. Hence a tensor is tight
as soon as its periodic operators are sums of products of unitaries with operators of nonvanishing
density.

## Main results

* `MPOTensor.eq_zero_of_isNegligible`: admissible tensors of nonvanishing density have no nonzero
  negligible vectors.
-/

@[expose] public section

open MPTensor MPSTensor Filter Topology Matrix

open scoped Matrix Kronecker

namespace MPOTensor

variable {d D : ℕ}

/-- The Hilbert–Schmidt density `d ^ (-L) ‖O_L(C)‖²` tends to zero. -/
def HasVanishingDensity (C : MPOTensor d D) : Prop :=
  Tendsto (fun L => (∑ σ, ∑ τ, ‖mpo C L σ τ‖ ^ 2) / (d : ℝ) ^ L) atTop (𝓝 0)

theorem IsNegligible.add {S : MPOTensor d D} {u v : Fin D → ℂ} (hu : IsNegligible S u)
    (hv : IsNegligible S v) : IsNegligible S (u + v) := by
  have h := (Filter.Tendsto.add hu hv).const_mul 2
  rw [add_zero, mul_zero] at h
  refine squeeze_zero (fun n => div_nonneg (wordEnergy_nonneg _ _ n) (by positivity))
    (fun n => ?_) h
  rw [← add_div, ← mul_div_assoc]
  gcongr
  rw [wordEnergy, wordEnergy, wordEnergy, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Matrix.mulVec_add, WithLp.toLp_add]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (add_sq_le)

/-- If an admissible tensor has a nonzero negligible vector, all its vectors are negligible. -/
theorem isNegligible_of_ne_zero [NeZero d] {C : MPOTensor d D} (hC : C.IsAdmissible)
    {y : Fin D → ℂ} (hy : IsNegligible C y) (hy0 : y ≠ 0) (v : Fin D → ℂ) : IsNegligible C v := by
  let W : Submodule ℂ (Fin D → ℂ) :=
    { carrier := {v | IsNegligible C v}
      add_mem' := IsNegligible.add
      zero_mem' := by simp [IsNegligible, wordEnergy]
      smul_mem' := fun c v hv => hv.of_forall_mulVec_eq (c • 1) fun w => by
        rw [Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.one_mulVec] }
  rcases hC.isIrreducibleAction W fun p v hv => IsNegligible.mulVec hv p with h | h
  · exact absurd ((Submodule.eq_bot_iff W).1 h y hy) hy0
  · exact (h ▸ Submodule.mem_top : v ∈ W)

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- The Cauchy–Schwarz inequality for the trace of a product. -/
theorem norm_trace_mul_le_frobenius {H : Type*} [Fintype H] (X Y : Matrix H H ℂ) :
    ‖(X * Y).trace‖ ≤ ‖X‖ * ‖Y‖ := by
  have hn : ∀ M : Matrix H H ℂ, ‖M‖ = Real.sqrt (∑ p : H × H, ‖M p.1 p.2‖ ^ 2) := fun M => by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Fintype.sum_prod_type]
    simp
  rw [← Matrix.frobenius_norm_transpose Y, hn, hn]
  refine le_trans ?_ (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Fintype.sum_prod_type',
    Matrix.transpose_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_mul_le _ _)

/-- The energies of the unit vectors sum to the squared Frobenius norms of the words. -/
theorem sum_wordEnergy_single (C : MPOTensor d D) (n : ℕ) :
    ∑ a, wordEnergy C (Pi.single a 1) n =
      ∑ w : Fin n → Fin d × Fin d, ‖Kraus.evalWord C (List.ofFn w)‖ ^ 2 := by
  simp only [wordEnergy]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq]
  simp only [EuclideanSpace.norm_sq_eq, Matrix.mulVec_single_one, Matrix.trace, Complex.re_sum,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.col_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The Hilbert–Schmidt norm of the periodic operator in terms of the word traces. -/
theorem sum_norm_sq_mpo_eq (C : MPOTensor d D) (n : ℕ) : ∑ σ, ∑ τ, ‖mpo C n σ τ‖ ^ 2 =
    ∑ w : Fin n → Fin d × Fin d, ‖(Kraus.evalWord C (List.ofFn w)).trace‖ ^ 2 := by
  rw [← Fintype.sum_prod_type', ← (Equiv.arrowProdEquivProdArrow _ _ _).sum_comp]
  exact Finset.sum_congr rfl fun w _ => by rw [mpo_apply_eq_trace_kraus_evalWord]; rfl

/-- The Hilbert–Schmidt norm of the periodic operator is estimated by the words. -/
theorem sum_norm_sq_mpo_le (C : MPOTensor d D) (n : ℕ) :
    ∑ σ, ∑ τ, ‖mpo C n σ τ‖ ^ 2 ≤
      D * ∑ w : Fin n → Fin d × Fin d, ‖Kraus.evalWord C (List.ofFn w)‖ ^ 2 := by
  rw [sum_norm_sq_mpo_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have h := norm_trace_mul_le_frobenius (Kraus.evalWord C (List.ofFn w)) 1
  rw [Matrix.mul_one] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (le_of_eq ?_)
  rw [mul_pow, mul_comm, ← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq
    (1 : Matrix (Fin D) (Fin D) ℂ)]
  simp

end Frobenius

theorem hasVanishingDensity_of_forall_isNegligible {C : MPOTensor d D}
    (h : ∀ v, IsNegligible C v) : HasVanishingDensity C := by
  have h1 := (tendsto_finsetSum Finset.univ fun a _ => h (Pi.single a 1)).const_mul (D : ℝ)
  simp only [Finset.sum_const_zero, mul_zero] at h1
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h1
  rw [← Finset.sum_div, ← mul_div_assoc]
  gcongr
  exact (sum_norm_sq_mpo_le C n).trans_eq (by rw [sum_wordEnergy_single])

/-- An admissible tensor of nonvanishing density has no nonzero negligible vector. -/
theorem eq_zero_of_isNegligible [NeZero d] {C : MPOTensor d D} (hC : C.IsAdmissible)
    (h : ¬ HasVanishingDensity C) {y : Fin D → ℂ} (hy : IsNegligible C y) : y = 0 := by
  by_contra hy0
  exact h (hasVanishingDensity_of_forall_isNegligible (isNegligible_of_ne_zero hC hy hy0))

/-! ### Fixed points -/

section FixedPoint

open scoped Matrix.Norms.Frobenius

/-- The words of a tensor in terms of its canonical gauge. -/
theorem exists_sum_norm_sq_evalWord_le_of_gauge {A B : MPOTensor d D} {X : GL (Fin D) ℂ} {c : ℂ}
    (hB : ∑ p, (B p)ᴴ * B p = 1)
    (hX : ∀ p, B p = X * (c • A p) * ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))
    (hc : c ≠ 0) :
    ∃ C : ℝ, ∀ m, ∑ w : Fin m → Fin d × Fin d, ‖Kraus.evalWord A (List.ofFn w)‖ ^ 2 ≤
      C * ((‖c‖ ^ 2)⁻¹) ^ m := by
  set Y : Matrix (Fin D) (Fin D) ℂ := ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
  have hYX : Y * X = 1 := X.inv_mul
  refine ⟨(‖Y‖ * ‖(X : Matrix (Fin D) (Fin D) ℂ)‖) ^ 2 * D, fun m => ?_⟩
  have hw : ∀ w : Fin m → Fin d × Fin d, ‖Kraus.evalWord A (List.ofFn w)‖ ^ 2 ≤
      ((‖c‖ ^ 2)⁻¹) ^ m * (‖Y‖ * ‖(X : Matrix (Fin D) (Fin D) ℂ)‖) ^ 2 *
        ‖Kraus.evalWord B (List.ofFn w)‖ ^ 2 := fun w => by
    have h : c ^ m • Kraus.evalWord A (List.ofFn w) = Y * Kraus.evalWord B (List.ofFn w) * X := by
      rw [evalWord_gauge X hX, Kraus.evalWord_smul, List.length_ofFn]
      simp only [← Matrix.mul_assoc]
      rw [hYX, Matrix.one_mul, Matrix.mul_assoc, hYX, Matrix.mul_one]
    have h1 : ‖c‖ ^ m * ‖Kraus.evalWord A (List.ofFn w)‖ ≤
        ‖Y‖ * ‖Kraus.evalWord B (List.ofFn w)‖ * ‖(X : Matrix (Fin D) (Fin D) ℂ)‖ := by
      rw [← norm_pow, ← norm_smul, h]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have hc' : 0 < (‖c‖ ^ 2) ^ m := by positivity
    rw [inv_pow, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hc']
    calc _ = (‖c‖ ^ m * ‖Kraus.evalWord A (List.ofFn w)‖) ^ 2 := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  refine (Finset.sum_le_sum fun w _ => hw w).trans (le_of_eq ?_)
  have h := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => M.trace.re)
    (Kraus.sum_evalWord_conjTranspose_mul_evalWord B hB m)
  simp only [Matrix.trace_sum, Complex.re_sum, Matrix.trace_one, Fintype.card_fin,
    Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, Complex.natCast_re] at h
  rw [← Finset.mul_sum, h]
  ring

open scoped ComplexOrder in
/-- **The fixed point.** For an admissible tensor of bounded and nonvanishing density there is
`Y > 0` with `∑_p (A^p)† Y A^p = d Y`. -/
theorem exists_posDef_sum_conjTranspose_mul_mul [NeZero d] {A : MPOTensor d D}
    (hA : A.IsAdmissible) {K : ℝ}
    (hK : ∀ L, 0 < L → ∑ σ, ∑ τ, ‖mpo A L σ τ‖ ^ 2 ≤ K * (d : ℝ) ^ L)
    (h : ¬ HasVanishingDensity A) :
    ∃ Y : Matrix (Fin D) (Fin D) ℂ, Y.PosDef ∧ ∑ p, (A p)ᴴ * Y * A p = (d : ℂ) • Y := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  obtain ⟨B, X, c, hB, hX, hc0, hc⟩ := exists_leftCanonical_gauge hA hK
  have hcd : ‖c‖ ^ 2 * d = 1 := by
    refine le_antisymm (not_lt.1 fun hlt => h ?_) hc
    obtain ⟨C, hC⟩ := exists_sum_norm_sq_evalWord_le_of_gauge hB hX hc0
    have hq := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (‖c‖ ^ 2 * d)⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ hlt)).const_mul (D * C)
    rw [mul_zero] at hq
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hq
    rw [div_le_iff₀ (by positivity)]
    refine ((sum_norm_sq_mpo_le A n).trans (mul_le_mul_of_nonneg_left (hC n)
      (Nat.cast_nonneg D))).trans (le_of_eq ?_)
    rw [mul_inv, mul_pow, inv_pow (d : ℝ)]
    field_simp
  refine ⟨(X : Matrix (Fin D) (Fin D) ℂ)ᴴ * X, ?_, ?_⟩
  · exact Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_of_isUnit X.isUnit)
  · set Y : Matrix (Fin D) (Fin D) ℂ := ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
    have hYX : Y * X = 1 := X.inv_mul
    have hBX : ∀ p, B p * X = c • ((X : Matrix (Fin D) (Fin D) ℂ) * A p) := fun p => by
      rw [hX, Matrix.mul_assoc, hYX, Matrix.mul_one, Matrix.mul_smul]
    have h1 : ∑ p, (B p * (X : Matrix (Fin D) (Fin D) ℂ))ᴴ * (B p * X) =
        (X : Matrix (Fin D) (Fin D) ℂ)ᴴ * X := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc (B _)ᴴ, ← Matrix.mul_sum, ← Matrix.sum_mul, hB, Matrix.one_mul]
    have hcd' : (d : ℂ) * (star c * c) = 1 := by
      rw [Complex.star_def, Complex.conj_mul']; exact_mod_cast (mul_comm _ _).trans hcd
    conv_rhs => rw [← h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hBX, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_assoc (d : ℂ), hcd', one_smul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

end FixedPoint

/-! ### Transposition -/

/-- The tensor with transposed bond matrices; its operators are those of `A` on the reflected
chain. -/
def bondTranspose (A : MPOTensor d D) : MPOTensor d D := fun p => (A p)ᵀ

theorem evalWord_bondTranspose (A : MPOTensor d D) (w : List (Fin d × Fin d)) :
    Kraus.evalWord (bondTranspose A) w = (Kraus.evalWord A w.reverse)ᵀ := by
  rw [Kraus.evalWord_transpose, List.reverse_reverse]; rfl

theorem mpo_bondTranspose (A : MPOTensor d D) (L : ℕ) :
    mpo (bondTranspose A) L = (mpo A L).submatrix (· ∘ Fin.rev) (· ∘ Fin.rev) := by
  ext σ τ
  rw [Matrix.submatrix_apply, mpo_apply_eq_trace_kraus_evalWord, mpo_apply_eq_trace_kraus_evalWord,
    evalWord_bondTranspose, Matrix.trace_transpose]
  congr 2
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Function.comp_apply]
  congr 2 <;> · ext; simp [Fin.val_rev]; lia

theorem sum_norm_sq_mpo_bondTranspose (A : MPOTensor d D) (L : ℕ) :
    ∑ σ, ∑ τ, ‖mpo (bondTranspose A) L σ τ‖ ^ 2 = ∑ σ, ∑ τ, ‖mpo A L σ τ‖ ^ 2 := by
  let e : (Fin L → Fin d) ≃ (Fin L → Fin d) := Fin.revPerm.arrowCongr (Equiv.refl _)
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [mpo_bondTranspose, Matrix.submatrix_apply]
  congr 3 <;> · ext i; simp [e, Equiv.arrowCongr]

theorem hasVanishingDensity_bondTranspose {A : MPOTensor d D} :
    HasVanishingDensity (bondTranspose A) ↔ HasVanishingDensity A := by
  simp only [HasVanishingDensity, sum_norm_sq_mpo_bondTranspose]

open scoped ComplexOrder in
/-- For an admissible tensor of bounded and nonvanishing density there is `X > 0` with
`∑_p A^p X (A^p)† = d X`. -/
theorem exists_posDef_sum_mul_mul_conjTranspose [NeZero d] {A : MPOTensor d D}
    (hA : A.IsAdmissible) {K : ℝ}
    (hK : ∀ L, 0 < L → ∑ σ, ∑ τ, ‖mpo A L σ τ‖ ^ 2 ≤ K * (d : ℝ) ^ L)
    (h : ¬ HasVanishingDensity A) :
    ∃ X : Matrix (Fin D) (Fin D) ℂ, X.PosDef ∧ ∑ p, A p * X * (A p)ᴴ = (d : ℂ) • X := by
  obtain ⟨Y, hY, hY'⟩ := exists_posDef_sum_conjTranspose_mul_mul (A := bondTranspose A)
    hA.transpose (fun L hL => (sum_norm_sq_mpo_bondTranspose A L).trans_le (hK L hL))
    (hasVanishingDensity_bondTranspose.not.2 h)
  refine ⟨Yᵀ, hY.transpose, ?_⟩
  rw [← Matrix.transpose_smul, ← hY', Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc]
  rfl

/-! ### Tightness from the periodic operators -/

/-- **Tightness from the periodic operators.** If the periodic operators of `S` are sums of those of
admissible tensors of nonvanishing density, then `S` and its transpose are tight. -/
theorem isTight_of_forall_mpo_eq_sum [NeZero d] {ι : Type*} [Fintype ι] {S : MPOTensor d D}
    {D' : ι → ℕ} {C : ∀ s, MPOTensor d (D' s)} (hC : ∀ s, (C s).IsAdmissible)
    (hd : ∀ s, ¬ HasVanishingDensity (C s))
    (h : ∀ L, 0 < L → mpo S L = ∑ s, mpo (C s) L) :
    IsTight S ∧ IsTight (bondTranspose S) := by
  classical
  have htr : ∀ w : List (Fin d × Fin d), w ≠ [] → (Kraus.evalWord S w).trace =
      ∑ s, (Kraus.evalWord (C s) w).trace := fun w hw => by
    simp only [trace_evalWord_eq_mpo, h _ (List.length_pos_iff.2 hw), Matrix.sum_apply]
  obtain ⟨P⟩ := (nonempty_multiBlockCompression_iff (S := Finset.univ) fun s _ => hC s).2 htr
  obtain ⟨Q⟩ := (nonempty_multiBlockCompression_iff (S := Finset.univ) (B := bondTranspose S)
    (C := fun s => bondTranspose (C s)) fun s _ => (hC s).transpose).2 fun w hw => by
      simp only [evalWord_bondTranspose, Matrix.trace_transpose]
      exact htr _ (by simpa using hw)
  exact ⟨isTight_of_multiBlockCompression P fun s _ y hy =>
      eq_zero_of_isNegligible (hC s) (hd s) hy,
    isTight_of_multiBlockCompression Q fun s _ y hy =>
      eq_zero_of_isNegligible (hC s).transpose (hasVanishingDensity_bondTranspose.not.2 (hd s)) hy⟩

/-! ### Multiplication by unitaries -/

/-- **Dressing by invertible operators.** If the periodic operators of `U M V` are those of an
admissible tensor, where `U` and `V` are inverted by matrix product operators, then the periodic
operators of `M` are those of an admissible tensor: exactly one irreducible diagonal block of `M` is
nonzero. -/
theorem exists_isAdmissible_forall_mpo_eq [NeZero d] {DM DC DU DU' DV DV' : ℕ}
    {M : MPOTensor d DM} {C : MPOTensor d DC} (hC : C.IsAdmissible) {U : MPOTensor d DU}
    {U' : MPOTensor d DU'} {V : MPOTensor d DV} {V' : MPOTensor d DV'}
    (hU : ∀ L, 0 < L → mpo U' L * mpo U L = 1) (hV : ∀ L, 0 < L → mpo V L * mpo V' L = 1)
    (h : ∀ L, 0 < L → mpo U L * mpo M L * mpo V L = mpo C L) :
    ∃ (D' : ℕ) (C' : MPOTensor d D'), C'.IsAdmissible ∧ ∀ L, 0 < L → mpo C' L = mpo M L := by
  have hsum : ∀ {D₀ r : ℕ} {B : MPOTensor d D₀} {D' : Fin r → ℕ} {E : ∀ k, MPOTensor d (D' k)},
      MultiBlockCompression B Finset.univ E → ∀ L, 0 < L → mpo B L = ∑ k, mpo (E k) L := by
    intro D₀ r B D' E P L hL
    ext σ τ
    rw [Matrix.sum_apply, mpo_apply_eq_trace_kraus_evalWord,
      P.trace_evalWord_eq_sum _ (by simpa using hL.ne')]
    simp only [mpo_apply_eq_trace_kraus_evalWord]
  have hne : ∀ {D₀ : ℕ} {E : MPOTensor d D₀}, E.IsAdmissible → ¬ ∀ L, 0 < L → mpo E L = 0 := by
    intro D₀ E hE h0
    obtain ⟨w, hw, htr⟩ := exists_ne_nil_and_trace_evalWord_ne_zero hE
    rw [trace_evalWord_eq_mpo, h0 _ (List.length_pos_iff.2 hw)] at htr
    exact htr rfl
  obtain ⟨r, D', E, hE, ⟨P⟩⟩ := exists_isAdmissible_multiBlockCompression M
  -- each dressed block has a nonzero irreducible block
  choose s F G hG hQ using fun k =>
    exists_isAdmissible_multiBlockCompression (mulTensor (mulTensor U (E k)) V)
  have hs : ∀ k, 0 < s k := fun k => Nat.pos_of_ne_zero fun h0 => hne (hE k) fun L hL => by
    have h1 := hsum (hQ k).some L hL
    have : IsEmpty (Fin (s k)) := by rw [h0]; infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty, mpo_mulTensor, mpo_mulTensor] at h1
    calc mpo (E k) L = mpo U' L * (mpo U L * mpo (E k) L * mpo V L) * mpo V' L := by
          simp only [Matrix.mul_assoc]
          rw [hV L hL, Matrix.mul_one, ← Matrix.mul_assoc, hU L hL, Matrix.one_mul]
      _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]
  -- the irreducible blocks of all dressed blocks are paired with the block `C`
  obtain ⟨e, -⟩ := exists_equiv_isGaugeRelated_of_sum_trace_eq
    (A := fun x : (k : Fin r) × Fin (s k) => G x.1 x.2) (A' := fun _ : Unit => C)
    (fun x => hG x.1 x.2) (fun _ => hC) fun w hw => by
      have hL := List.length_pos_iff.2 hw
      simp only [trace_evalWord_eq_mpo, ← Matrix.sum_apply, Finset.univ_unique,
        Finset.sum_singleton, ← h _ hL]
      rw [hsum P _ hL, Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_sigma]
      refine congrFun₂ (Finset.sum_congr rfl fun k _ => ?_) _ _
      rw [← mpo_mulTensor, ← mpo_mulTensor, hsum (hQ k).some _ hL]
  have hr : ∃ k : Fin r, ∀ k', k' = k :=
    ⟨(e.symm ()).1, fun k' => congrArg Sigma.fst
      (e.injective (Subsingleton.elim (e ⟨k', ⟨0, hs k'⟩⟩) (e (e.symm ()))))⟩
  obtain ⟨k, hk⟩ := hr
  refine ⟨D' k, E k, hE k, fun L hL => ?_⟩
  rw [hsum P L hL, Finset.sum_eq_single k (fun k' _ hk' => absurd (hk k') hk') (by simp)]

/-- Multiplication by unitaries does not change the Hilbert–Schmidt norm. -/
theorem sum_norm_sq_mul_mul {H : Type*} [Fintype H] [DecidableEq H] {U V : Matrix H H ℂ}
    (hU : U ∈ unitary (Matrix H H ℂ)) (hV : V ∈ unitary (Matrix H H ℂ)) (M : Matrix H H ℂ) :
    ∑ σ, ∑ τ, ‖(U * M * V) σ τ‖ ^ 2 = ∑ σ, ∑ τ, ‖M σ τ‖ ^ 2 := by
  have h : ∀ M : Matrix H H ℂ, ((∑ σ, ∑ τ, ‖M σ τ‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := fun M => by
    rw [Finset.sum_comm]
    simp [Matrix.trace, Matrix.mul_apply, Complex.conj_mul']
  apply Complex.ofReal_injective
  rw [h, h, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have hU' : Uᴴ * U = 1 := (Unitary.mem_iff.1 hU).1
  have hV' : V * Vᴴ = 1 := (Unitary.mem_iff.1 hV).2
  calc (Vᴴ * (Mᴴ * Uᴴ) * (U * M * V)).trace = (Vᴴ * (Mᴴ * (Uᴴ * U) * M) * V).trace := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU', Matrix.mul_one, Matrix.trace_mul_cycle, hV', Matrix.one_mul]

/-! ### Nonvanishing density of a factor -/

/-- If an admissible tensor has vanishing density, all its vectors are negligible: each matrix unit
is a combination of words, and the traces of longer words are entries of longer operators. -/
theorem HasVanishingDensity.isNegligible [NeZero d] {A : MPOTensor d D} (h : HasVanishingDensity A)
    (hA : A.IsAdmissible) (v : Fin D → ℂ) : IsNegligible A v := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  have hY : ∀ Y : Matrix (Fin D) (Fin D) ℂ, Tendsto (fun n =>
      (∑ w : Fin n → Fin d × Fin d, ‖(Y * Kraus.evalWord A (List.ofFn w)).trace‖ ^ 2) /
        (d : ℝ) ^ n) atTop (𝓝 0) := by
    intro Y
    have := hA.isSimpleModule
    obtain ⟨b, rfl⟩ := exists_wordEval_eq_of_isSimpleModule A Y
    induction b using MonoidAlgebra.induction_on with
    | of m =>
      set u : List (Fin d × Fin d) := m.toList
      have hu : A.wordEval (MonoidAlgebra.of ℂ _ m) = Kraus.evalWord A u := wordEval_ofWord A u
      have h1 := (h.comp (tendsto_add_atTop_nat u.length)).const_mul ((d : ℝ) ^ u.length)
      rw [mul_zero] at h1
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) h1
      rw [hu, Function.comp_apply, div_le_iff₀ (by positivity), pow_add]
      field_simp
      rw [Nat.add_comm n, sum_norm_sq_mpo_eq, ← (Fin.appendEquiv u.length n).sum_comp,
        Fintype.sum_prod_type]
      refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun _ _ => by positivity)
        (Finset.mem_univ u.get))
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Kraus.evalWord_append]
      change _ = ‖(Kraus.evalWord A (List.ofFn (Fin.append u.get w))).trace‖ ^ 2
      rw [List.ofFn_fin_append, List.ofFn_get]
    | add x y hx hy =>
      have h1 := (hx.add hy).const_mul 2
      rw [add_zero, mul_zero] at h1
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) h1
      rw [← add_div, ← mul_div_assoc, ← Finset.sum_add_distrib, Finset.mul_sum]
      gcongr with w _
      rw [map_add, Matrix.add_mul, Matrix.trace_add]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le
    | smul r x hx =>
      have h1 := hx.const_mul (‖r‖ ^ 2)
      rw [mul_zero] at h1
      refine h1.congr fun n => ?_
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_smul, Matrix.smul_mul, Matrix.trace_smul, norm_smul, mul_pow]
  have h1 := tendsto_finsetSum Finset.univ fun a _ => hY (Matrix.vecMulVec v (Pi.single a 1))
  rw [Finset.sum_const_zero] at h1
  refine h1.congr fun n => ?_
  rw [← Finset.sum_div, Finset.sum_comm, wordEnergy]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, Matrix.single_one_vecMul, dotProduct_comm]
  rfl

open scoped Matrix.Norms.L2Operator in
theorem sum_norm_sq_mul_le {H H' : Type*} [Fintype H] [DecidableEq H] [Fintype H']
    (A : Matrix H' H ℂ) (M : Matrix H H ℂ) :
    ∑ x, ∑ y, ‖(A * M) x y‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ x, ∑ y, ‖A x y‖ ^ 2 := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.l2_opNorm_mulVec Mᴴ (WithLp.toLp 2 fun y => star (A x y))) 2
  rw [Matrix.l2_opNorm_conjTranspose, mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun y _ => ?_) (h.trans_eq (by simp))
  rw [← norm_star ((A * M) x y)]
  congr 2
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

open scoped Matrix.Norms.L2Operator in
/-- **Nonvanishing density of a factor.** Let `A` be admissible, let the open operators of its
adjoint be bounded, and let one irreducible diagonal block of `A A†` have nonvanishing density. Then
`A` has nonvanishing density. -/
theorem not_hasVanishingDensity_of_mulTensor [NeZero d] {A : MPOTensor d D} (hA : A.IsAdmissible)
    {c : ℝ} (hc : ∀ n, ‖openOp A n‖ ≤ c) {ι : Type*} [DecidableEq ι] {T : Finset ι}
    {D' : ι → ℕ} {C : ∀ s, MPOTensor d (D' s)}
    (P : MultiBlockCompression (mulTensor A (physicalAdjointTensor A)) T C) (s : {s // s ∈ T})
    (hs : ¬ HasVanishingDensity (C s)) : ¬ HasVanishingDensity A := by
  intro h
  refine hs (hasVanishingDensity_of_forall_isNegligible fun y => ?_)
  refine IsNegligible.of_forall_mulVec_eq (S := mulTensor A (physicalAdjointTensor A))
    (v := P.right s *ᵥ y) ?_ (P.left s) fun w => ?_
  · -- the string of `A A†` on a boundary vector is an open Gram operator of `A`
    set v := P.right s *ᵥ y
    let X : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun i j => v (finProdFinEquiv (i, j))
    have hv : v = boundaryVector X := by
      ext x
      obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective x
      rw [boundaryVector, Equiv.symm_apply_apply]
      rfl
    have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0)
    have h1 := (tendsto_finsetSum Finset.univ fun a _ =>
      h.isNegligible hA (Pi.single a 1)).const_mul ((‖X‖ * c) ^ 2)
    simp only [Finset.sum_const_zero, mul_zero] at h1
    rw [hv]
    refine squeeze_zero (fun n => div_nonneg (wordEnergy_nonneg _ _ n) (by positivity))
      (fun n => ?_) h1
    rw [← Finset.sum_div, ← mul_div_assoc, wordEnergy_boundaryVector]
    gcongr
    rw [openGram, Matrix.mul_assoc]
    refine (sum_norm_sq_mul_le _ _).trans ?_
    have h2 : ‖(X ⊗ₖ (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) * (openOp A n)ᴴ‖ ≤
        ‖X‖ * c := by
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_mul (Matrix.l2_opNorm_kronecker_one X).le (hc n) (norm_nonneg _)
        (norm_nonneg _)
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h2 2) (le_of_eq ?_) (by positivity)
      (by positivity)
    simp only [wordEnergy, EuclideanSpace.norm_sq_eq, Matrix.mulVec_single_one,
      Fintype.sum_prod_type]
    let e := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin d) fun _ => Fin d).symm
    simp only [← e.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin D)) (t := Finset.univ (α := Fin n → Fin d)),
      Finset.sum_comm (s := Finset.univ (α := Fin D)) (t := Finset.univ (α := Fin n → Fin d))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    rfl
  · rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← P.left_mul_evalWord_mul_right s w,
      Matrix.mul_assoc]

end MPOTensor
