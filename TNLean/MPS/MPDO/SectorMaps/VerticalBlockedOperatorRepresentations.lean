/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPDO.Coefficients.BNTAlgebraTensorClause
import TNLean.MPS.MPDO.SectorMaps.VerticalSectorIdentity
import TNLean.MPS.Tensor.DirectSum.BlockAssembly
import TNLean.MPS.Tensor.Tactic
import TNLean.MPS.Operator.PairAlphabet

/-!
# Simultaneous operator representations of a blocked vertical tensor

This file develops the two closed-chain representations of the two-site
blocked tensor used in CPSV16, Appendix C.4, lines 2011--2018.  The first
step identifies its vertical reading with the product of two copies of the
one-site vertical tensor.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Appendix C.4, lines 2011--2018
-/

open scoped Matrix BigOperators ComplexOrder Kronecker

noncomputable section

namespace MPOTensor

variable {d D : ℕ}

/-- The vertical reading of a two-site physical block is the product tensor
of two copies of the one-site vertical reading, up to the canonical two-site
physical index equivalence.

This is the local tensor identity underlying the second representation of
the blocked closed-chain operator in CPSV16, Appendix C.4, lines 2011--2018.
-/
theorem verticalTensor_blockOp_two (M : MPOTensor d D) (ab : Fin D × Fin D) :
    verticalTensor (M.blockOp 2) ab =
      (mulTensor (verticalTensor M) (verticalTensor M) ab).submatrix
        (finProdFinEquiv ∘ finTwoArrowEquiv (Fin d))
        (finProdFinEquiv ∘ finTwoArrowEquiv (Fin d)) := by
  ext x y
  simp [verticalTensor, MPTensor.blockOp_apply, mulTensor,
    Matrix.mul_apply, Matrix.sum_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, finTwoArrowEquiv]

/-- The vertical reading of the two-site physical block has the same closed-chain
matrix product vectors as the product of two copies of the one-site vertical
reading. -/
theorem sameMPV₂_verticalTensor_blockOp_two_mulTensor (M : MPOTensor d D) :
    MPTensor.SameMPV₂ (verticalTensor (M.blockOp 2))
      (mulTensor (verticalTensor M) (verticalTensor M)) := by
  let e : (Fin 2 → Fin d) ≃ Fin (d * d) := (finTwoArrowEquiv (Fin d)).trans finProdFinEquiv
  have hEval : ∀ w : List (Fin D × Fin D),
      Kraus.evalWord (verticalTensor (M.blockOp 2)) w =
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
  simp only [MPTensor.mpv, MPTensor.coeff, hEval]
  simpa [Matrix.reindex_apply] using
    (Matrix.trace_reindex e.symm
      (Kraus.evalWord (mulTensor (verticalTensor M) (verticalTensor M)) (List.ofFn σ)))

/-- Bond-polymorphic positive-length MPV equality from a coisometric
reconstruction. -/
theorem sameMPV₂Pos_of_coisometry_reconstruction_bond
    {α β : Type*} [Fintype β] [DecidableEq β] {r : ℕ}
    (A : MPTensor α β) (B : MPTensor α (Fin r))
    (U : Matrix (Fin r) β ℂ) (hU : U * Uᴴ = 1)
    (hRec : ∀ a, A a = Uᴴ * B a * U) :
    MPTensor.SameMPV₂Pos A B := by
  intro N hN σ
  have hEval : ∀ (w : List α), w ≠ [] →
      Kraus.evalWord A w = Uᴴ * Kraus.evalWord B w * U := by
    intro w hw
    induction w with
    | nil => exact absurd rfl hw
    | cons a w ih =>
      cases w with
      | nil => simp [Kraus.evalWord, hRec a]
      | cons b w' =>
        rw [Kraus.evalWord_cons, ih (List.cons_ne_nil b w'), hRec a]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᴴ, hU, Matrix.one_mul]
        simp only [Kraus.evalWord_cons, Matrix.mul_assoc]
  simp only [MPTensor.mpv, MPTensor.coeff]
  rw [hEval (List.ofFn σ) (by simp [List.ofFn_eq_nil_iff, hN.ne']),
    Matrix.trace_mul_cycle, hU, Matrix.one_mul]


variable {D g : ℕ} {dim mult : Fin g → ℕ}

/-- Closed chains of a vertical assembly split into its weighted sector
closed chains.

This is the block-diagonal expansion used in CPSV16, Appendix C.4, lines
2011--2018. -/
theorem mpo_verticalAssembledTensor_eq_sum
    (weight : (α : Fin g) → Fin (mult α) → ℂ)
    (A : (α : Fin g) → MPOTensor D (dim α)) (L : ℕ) :
    mpo (verticalAssembledTensor dim mult weight A) L =
      ∑ α, (∑ q, weight α q ^ L) • mpo (A α) L := by
  ext σ τ
  rw [← mpv_pair (verticalAssembledTensor dim mult weight A) σ τ]
  rw [mpv_verticalAssembledTensor_eq_sum, Fintype.sum_sigma]
  simp only [Matrix.sum_apply, Matrix.smul_apply, ← mpv_pair, smul_eq_mul, Finset.sum_mul]

/-- A coisometric vertical canonical-form reconstruction gives the weighted
sector expansion of every positive-length closed chain.

Source: CPSV16, Appendix C.4, lines 2011--2018. -/
theorem mpo_eq_sum_of_coisometry_reconstruction
    (weight : (α : Fin g) → Fin (mult α) → ℂ)
    (A : (α : Fin g) → MPOTensor D (dim α))
    (T : MPOTensor D d)
    (U : Matrix
      (Fin (∑ q : Fin (∑ α : Fin g, mult α), verticalCopyDim dim mult q))
      (Fin d) ℂ)
    (hU : U * Uᴴ = 1)
    (hReconstruct : ∀ v,
      T v = Uᴴ * verticalAssembledTensor dim mult weight A v * U)
    {L : ℕ} (hL : 0 < L) :
    mpo T L =
      ∑ α, (∑ q, weight α q ^ L) • mpo (A α) L := by
  calc
    mpo T L =
        mpo (verticalAssembledTensor dim mult weight A) L := by
      ext σ τ
      rw [← mpv_pair, ← mpv_pair]
      exact MPSTensor.sameMPV₂Pos_of_coisometry_reconstruction
        T (verticalAssembledTensor dim mult weight A) U hU hReconstruct L hL _
    _ = _ := mpo_verticalAssembledTensor_eq_sum weight A L

/-- Unitary conjugacy after reindexing, with a common scalar on every tensor
letter, multiplies the length-`L` closed-chain operator by the `L`-th power of
that scalar.

This is the gauge-invariance step in CPSV16, Appendix C.4, lines 2011--2018. -/
theorem mpo_eq_pow_smul_of_unitary_reindex
    {n₁ n₂ : ℕ} (A₁ : MPOTensor D n₁)
    (A₂ : MPOTensor D n₂) (c : ℂ) (hDim : n₁ = n₂)
    (V : Matrix.unitaryGroup (Fin n₂) ℂ)
    (hLetter : ∀ ab,
      A₂ ab = c • ((V : Matrix (Fin n₂) (Fin n₂) ℂ) *
        Matrix.reindexAlgEquiv ℂ ℂ (finCongr hDim) (A₁ ab) *
          (V : Matrix (Fin n₂) (Fin n₂) ℂ)ᴴ))
    (L : ℕ) :
    mpo (A₂) L = c ^ L • mpo (A₁) L := by
  classical
  let A₁' : MPOTensor D n₂ := fun ab =>
    Matrix.reindexAlgEquiv ℂ ℂ (finCongr hDim) (A₁ ab)
  have hReindex : MPTensor.SameMPV₂ A₁ A₁' := by
    mpv_ext
    simp only [MPTensor.mpv, MPTensor.coeff]
    change Matrix.trace (Kraus.evalWord A₁ (List.ofFn σ)) =
      Matrix.trace (Kraus.evalWord
        (fun ab => Matrix.reindex (finCongr hDim) (finCongr hDim) (A₁ ab))
        (List.ofFn σ))
    have hEval := MPSTensor.evalWord_reindex (e := finCongr hDim) (A := A₁)
      (List.ofFn σ)
    calc
      Matrix.trace (Kraus.evalWord A₁ (List.ofFn σ)) =
          Matrix.trace (Matrix.reindex (finCongr hDim) (finCongr hDim)
          (Kraus.evalWord A₁ (List.ofFn σ))) := by
            symm
            apply Matrix.trace_reindex
      _ = Matrix.trace (Kraus.evalWord
          (fun ab => Matrix.reindex (finCongr hDim) (finCongr hDim) (A₁ ab))
          (List.ofFn σ)) := congrArg Matrix.trace hEval.symm
  have hScaled (N : ℕ) (σ : Fin N → Fin D × Fin D) :
      MPTensor.mpv A₂ σ = c ^ N * MPTensor.mpv A₁' σ := by
    have hA₂ : A₂ = fun ab => c • ((V : Matrix (Fin n₂) (Fin n₂) ℂ) *
        A₁' ab * (V : Matrix (Fin n₂) (Fin n₂) ℂ)ᴴ) := by
      funext ab
      exact hLetter ab
    rw [hA₂, MPSTensor.mpv_smul]
    congr 1
    have hGauge := MPSTensor.sameMPV_conj_unitary A₁' (star V)
    simpa only [Unitary.coe_star, star_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose] using (hGauge N σ).symm
  ext σ τ
  simp only [Matrix.smul_apply]
  let pair : Fin L → Fin D × Fin D := fun n => (σ n, τ n)
  calc
    mpo (A₂) L σ τ = MPTensor.mpv A₂ pair := by
      rw [← mpv_pair]
    _ = c ^ L * MPTensor.mpv A₁' pair := hScaled L pair
    _ = c ^ L * MPTensor.mpv A₁ pair := by rw [hReindex L pair]
    _ = c ^ L * mpo (A₁) L σ τ := by
      rw [← mpv_pair]

/-- A coisometric vertical canonical-form reconstruction of the two-site physical
block gives the weighted sector expansion of every positive-length closed chain
of the squared vertical tensor.

Source: CPSV16, Appendix C.4, lines 2011--2018. -/
theorem mpo_mulTensor_verticalTensor_eq_sum_of_blockOp_two_coisometry
    (weight : (α : Fin g) → Fin (mult α) → ℂ)
    (A : (α : Fin g) → MPOTensor D (dim α))
    (M : MPOTensor d D)
    (U₂ : Matrix
      (Fin (∑ q : Fin (∑ α : Fin g, mult α), verticalCopyDim dim mult q))
      (Fin 2 → Fin d) ℂ)
    (hU₂ : U₂ * U₂ᴴ = 1)
    (hReconstruct₂ : ∀ ab,
      verticalTensor (M.blockOp 2) ab =
        U₂ᴴ * verticalAssembledTensor dim mult weight A ab * U₂)
    {L : ℕ} (hL : 0 < L) :
    mpo (mulTensor (verticalTensor M) (verticalTensor M)) L =
      ∑ α, (∑ q, weight α q ^ L) • mpo (A α) L := by
  calc
    mpo (mulTensor (verticalTensor M) (verticalTensor M)) L =
        mpo (verticalAssembledTensor dim mult weight A) L := by
      ext σ τ
      rw [← mpv_pair, ← mpv_pair]
      exact ((sameMPV₂_verticalTensor_blockOp_two_mulTensor M L _).symm).trans
        (sameMPV₂Pos_of_coisometry_reconstruction_bond
          (verticalTensor (M.blockOp 2)) (verticalAssembledTensor dim mult weight A)
          U₂ hU₂ hReconstruct₂ L hL _)
    _ = _ := mpo_verticalAssembledTensor_eq_sum weight A L

/-- The two closed-chain representations, given the sector correspondence
and its coefficient comparison.

This is the algebraic assembly of CPSV16, Appendix C.4, lines 2011--2018. -/
theorem blockedVerticalOperatorRepresentations_of_unitaryBlockEquiv
    {g₁ g₂ d D : ℕ}
    (dim₁ mult₁ : Fin g₁ → ℕ)
    (weight₁ : (α : Fin g₁) → Fin (mult₁ α) → ℂ)
    (dim₂ mult₂ : Fin g₂ → ℕ)
    (weight₂ : (β : Fin g₂) → Fin (mult₂ β) → ℂ)
    (M : MPOTensor d D)
    (A₁ : (α : Fin g₁) → MPOTensor D (dim₁ α))
    (A₂ : (β : Fin g₂) → MPOTensor D (dim₂ β))
    (U₁ : Matrix
      (Fin (∑ q : Fin (∑ α : Fin g₁, mult₁ α), verticalCopyDim dim₁ mult₁ q))
      (Fin d) ℂ)
    (U₂ : Matrix
      (Fin (∑ q : Fin (∑ β : Fin g₂, mult₂ β), verticalCopyDim dim₂ mult₂ q))
      (Fin 2 → Fin d) ℂ)
    (hU₁ : U₁ * U₁ᴴ = 1)
    (hU₂ : U₂ * U₂ᴴ = 1)
    (hReconstruct₁ : ∀ ab, verticalTensor M ab =
      U₁ᴴ * verticalAssembledTensor dim₁ mult₁ weight₁ A₁ ab * U₁)
    (hReconstruct₂ : ∀ ab, verticalTensor (M.blockOp 2) ab =
      U₂ᴴ * verticalAssembledTensor dim₂ mult₂ weight₂ A₂ ab * U₂)
    (sigma : Fin g₁ ≃ Fin g₂)
    (hDim : ∀ i, dim₁ i = dim₂ (sigma i))
    (V : ∀ i, Matrix.unitaryGroup (Fin (dim₂ (sigma i))) ℂ)
    (hLetter : ∀ (i : Fin g₁) (ab : Fin D × Fin D),
      A₂ (sigma i) ab =
        (verticalMultiplicityTrace weight₁ i /
          verticalMultiplicityTrace weight₂ (sigma i)) •
        ((V i : Matrix (Fin (dim₂ (sigma i))) (Fin (dim₂ (sigma i))) ℂ) *
          Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i)) (A₁ i ab) *
          (V i : Matrix (Fin (dim₂ (sigma i))) (Fin (dim₂ (sigma i))) ℂ)ᴴ))
    {L : ℕ} (hL : 0 < L) :
    mpo (mulTensor (verticalTensor M) (verticalTensor M)) L =
        ∑ i,
          (((verticalMultiplicityTrace weight₁ i /
              verticalMultiplicityTrace weight₂ (sigma i)) ^ L) *
            (∑ q, weight₂ (sigma i) q ^ L)) •
            mpo (A₁ i) L ∧
      mpo (mulTensor (verticalTensor M) (verticalTensor M)) L =
        ∑ i, ∑ j,
          ((∑ q, weight₁ i q ^ L) * (∑ r, weight₁ j r ^ L)) •
            (mpo (A₁ i) L *
              mpo (A₁ j) L) := by
  have hOne := mpo_eq_sum_of_coisometry_reconstruction
    weight₁ A₁ (verticalTensor M) U₁ hU₁ hReconstruct₁ hL
  have hTwo := mpo_mulTensor_verticalTensor_eq_sum_of_blockOp_two_coisometry
    weight₂ A₂ M U₂ hU₂ hReconstruct₂ hL
  constructor
  · rw [hTwo]
    rw [← sigma.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [mpo_eq_pow_smul_of_unitary_reindex
      (A₁ i) (A₂ (sigma i))
      (verticalMultiplicityTrace weight₁ i /
        verticalMultiplicityTrace weight₂ (sigma i))
      (hDim i) (V i) (hLetter i) L]
    rw [smul_smul, mul_comm]
  · rw [mpo_mulTensor, hOne]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- The one-site and blocked vertical canonical forms give two simultaneous
representations of the same positive-length blocked closed-chain operator.
The sector relabelling, bond-dimension identifications, and unitary gauges are
the witnesses obtained from the transported vertical-sector comparison.

Source: CPSV16, arXiv:1606.00608, Appendix C.4, lines 2001--2018. The first
conjunct retains the tensor-letter identity of lines 2001--2008; the two
operator representations are lines 2011--2018.

**Local fix (blocked coefficient exponent):** CPSV16 Appendix C.4, line 2013
prints $m_γ^L/n_γ$. The line-2008 tensor scaling and line 2040 give
$(m_γ/n_γ)^L$. Documented in
`docs/paper-gaps/cpsv16_blocked_operator_trace_ratio_exponent.tex`. -/
theorem transportedVerticalSector_exists_blockedOperatorRepresentations
    {g₁ g₂ d D : ℕ}
    (h : VerticalSectorHypotheses
      (g₁ := g₁) (g₂ := g₂) (d := d) (D := D))
    {L : ℕ} (hL : 0 < L) :
    ∃ sigma : Fin g₁ ≃ Fin g₂,
      ∃ hDim : ∀ i, h.dim₁ i = h.dim₂ (sigma i),
        ∃ V : ∀ i, Matrix.unitaryGroup (Fin (h.dim₂ (sigma i))) ℂ,
          (∀ (i : Fin g₁) (ab : Fin D × Fin D),
            h.A₂ (sigma i) ab =
              (verticalMultiplicityTrace h.weight₁ i /
                verticalMultiplicityTrace h.weight₂ (sigma i)) •
              ((V i : Matrix (Fin (h.dim₂ (sigma i)))
                  (Fin (h.dim₂ (sigma i))) ℂ) *
                Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i)) (h.A₁ i ab) *
                (V i : Matrix (Fin (h.dim₂ (sigma i)))
                  (Fin (h.dim₂ (sigma i))) ℂ)ᴴ)) ∧
          mpo (mulTensor (verticalTensor h.M) (verticalTensor h.M)) L =
              ∑ i,
                (((verticalMultiplicityTrace h.weight₁ i /
                    verticalMultiplicityTrace h.weight₂ (sigma i)) ^ L) *
                  (∑ q, h.weight₂ (sigma i) q ^ L)) •
                  mpo (h.A₁ i) L ∧
          mpo (mulTensor (verticalTensor h.M) (verticalTensor h.M)) L =
            ∑ i, ∑ j,
              ((∑ q, h.weight₁ i q ^ L) * (∑ r, h.weight₁ j r ^ L)) •
                (mpo (h.A₁ i) L *
                  mpo (h.A₁ j) L) := by
  obtain ⟨sigma, hDim, V, _, hLetter⟩ :=
    transportedVerticalSector_exists_unitaryBlockEquiv_coefficient_eq h
  obtain ⟨hFirst, hSecond⟩ :=
    blockedVerticalOperatorRepresentations_of_unitaryBlockEquiv
      h.dim₁ h.mult₁ h.weight₁ h.dim₂ h.mult₂ h.weight₂ h.M h.A₁ h.A₂
      h.U₁ h.U₂ h.hU₁ h.hU₂ h.hReconstruct₁ h.hReconstruct₂
      sigma hDim V hLetter hL
  exact ⟨sigma, hDim, V, hLetter, hFirst, hSecond⟩

end MPOTensor
