/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Kronecker.PiKronecker
public import TNLean.PEPS.Tensor.SquareLattice.SquareLatticeBoundaryRFP
import QICLean.Algebra.Kronecker.FiniteKroneckerProduct
import QICLean.Algebra.Word.OrderedProduct

/-!
# Matrix product operator symmetries of the transfer operator of a PEPS

The row-to-row transfer operator `T` of a square-lattice PEPS on a ring is
`ρ ↦ ∑_s R_s ρ R_s†`, where `R_s` is the row of tensors with physical configuration `s`. If two
matrix product operators `O` and `O'` can be pulled through the tensor, up to the same on-site
unitary on the physical space, then `T(O ρ O'†) = O T(ρ) O'†`. Hence `O ρ O'†` is a fixed point
whenever `ρ` is, and a unique fixed point is invariant under a unitary `O`.

For a symmetry-protected phase the physical unitary is `U_g` and `O = O' = O_g`; for topological
order there is no physical action, and any two operators may be combined.

## References

* arXiv:2011.12127, `Papers/2011.12127/TN-Review-main.tex`, lines 1556–1560.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker

namespace TNLean.PEPS

variable {d Dh Dv χ χ' N : ℕ}

/-- The matrix of a square-lattice tensor on the horizontal bond at fixed vertical indices `u`, `b`
and physical index `s`. -/
def horizontalMatrix (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ) (u b : Fin Dv)
    (s : Fin d) : Matrix (Fin Dh) (Fin Dh) ℂ :=
  Matrix.of fun l r => A l r u b s

/-- The row of `N` tensors on a ring with physical configuration `s`, as an operator on the vertical
bonds. Source: arXiv:2011.12127, lines 1556–1558. -/
noncomputable def rowOperator (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ)
    (s : Fin N → Fin d) : Matrix (Fin N → Fin Dv) (Fin N → Fin Dv) ℂ :=
  Matrix.of fun u b => (List.ofFn fun k => horizontalMatrix A (u k) (b k) (s k)).prod.trace

private theorem trace_prod_ofFn_kronecker {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {N : ℕ} (P : Fin N → Matrix m m ℂ) (Q : Fin N → Matrix n n ℂ) :
    (List.ofFn fun k => P k ⊗ₖ Q k).prod.trace =
      (List.ofFn P).prod.trace * (List.ofFn Q).prod.trace := by
  have h : (List.ofFn fun k => P k ⊗ₖ Q k).prod = (List.ofFn P).prod ⊗ₖ (List.ofFn Q).prod := by
    induction N with
    | zero => simp
    | succ N ih => simp only [List.ofFn_succ, List.prod_cons, ih, Matrix.mul_kronecker_mul]
  rw [h, Matrix.trace_kronecker]

/-- **The transfer operator is completely positive, with the rows as Kraus operators:**
`T(ρ) = ∑_s R_s ρ R_s†`. Source: arXiv:2011.12127, lines 1556–1558. -/
theorem rowTransferOperator_eq_sum_rowOperator (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ)
    (ρ : Matrix (Fin N → Fin Dv) (Fin N → Fin Dv) ℂ) :
    rowTransferOperator A N ρ = ∑ s : Fin N → Fin d, rowOperator A s * ρ * (rowOperator A s)ᴴ := by
  have h1 : ∀ u b u' b' : Fin N → Fin Dv,
      ((List.ofFn fun k => localTransferMatrix A (u k) (b k) (u' k) (b' k)).prod).trace =
        ∑ s : Fin N → Fin d, rowOperator A s u b * star (rowOperator A s u' b') := by
    intro u b u' b'
    have h2 : ∀ k, Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv.symm
        (localTransferMatrix A (u k) (b k) (u' k) (b' k)) =
        ∑ s : Fin d, horizontalMatrix A (u k) (b k) s ⊗ₖ
          (horizontalMatrix A (u' k) (b' k) s).map (starRingEnd ℂ) := fun k => by
      ext ⟨l, l'⟩ ⟨r, r'⟩
      simp [horizontalMatrix, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    have h3 : ∀ P : Matrix (Fin (Dh * Dh)) (Fin (Dh * Dh)) ℂ,
        (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv.symm P).trace = P.trace := fun P =>
      finProdFinEquiv.sum_comp fun i => P i i
    have h4 : ∀ Q : Fin N → Matrix (Fin Dh) (Fin Dh) ℂ,
        (List.ofFn fun k => (Q k).map (starRingEnd ℂ)).prod.trace =
          star (List.ofFn Q).prod.trace := fun Q => by
      have h5 := map_list_prod (starRingEnd ℂ).mapMatrix (List.ofFn Q)
      rw [List.map_ofFn] at h5
      exact (congrArg Matrix.trace h5.symm).trans (AddMonoidHom.map_trace _ _).symm
    rw [← h3, map_list_prod, List.map_ofFn]
    simp only [Function.comp_def, h2]
    rw [List.prod_ofFn_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [trace_prod_ofFn_kronecker, h4]; rfl
  ext u u'
  simp only [rowTransferOperator_apply, h1, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => by ring

/-- **Symmetries of the transfer operator from symmetries of the rows.** If two operators `O` and
`O'` can be pulled through every row, up to the same isometry `W` on the physical configurations,
then `T(O ρ O'†) = O T(ρ) O'†`. Source: arXiv:2011.12127, lines 1556–1560. -/
theorem rowTransferOperator_mul_mul_conjTranspose
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ)
    {W : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ} (hW : Wᴴ * W = 1)
    {O O' : Matrix (Fin N → Fin Dv) (Fin N → Fin Dv) ℂ}
    (hO : ∀ s, O * rowOperator A s = ∑ s', W s s' • (rowOperator A s' * O))
    (hO' : ∀ s, O' * rowOperator A s = ∑ s', W s s' • (rowOperator A s' * O'))
    (ρ : Matrix (Fin N → Fin Dv) (Fin N → Fin Dv) ℂ) :
    rowTransferOperator A N (O * ρ * O'ᴴ) = O * rowTransferOperator A N ρ * O'ᴴ := by
  have hW' : ∀ s' s'', ∑ s, W s s' * star (W s s'') = if s'' = s' then 1 else 0 := fun s' s'' => by
    have h := congrFun (congrFun hW s'') s'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  rw [rowTransferOperator_eq_sum_rowOperator, rowTransferOperator_eq_sum_rowOperator]
  symm
  calc O * (∑ s, rowOperator A s * ρ * (rowOperator A s)ᴴ) * O'ᴴ
      = ∑ s, (O * rowOperator A s) * ρ * (O' * rowOperator A s)ᴴ := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ∑ s, ∑ s', ∑ s'', (W s s' * star (W s s'')) •
          (rowOperator A s' * O * ρ * (rowOperator A s'' * O')ᴴ) := by
        simp only [hO, hO', Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
          Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_comm.trans ?_
        exact Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun s'' _ => by rw [mul_comm]
    _ = ∑ s', ∑ s'', (∑ s, W s s' * star (W s s'')) •
          (rowOperator A s' * O * ρ * (rowOperator A s'' * O')ᴴ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.sum_smul]
    _ = _ := by
        simp only [hW', ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- A matrix product operator can be **pulled through** a square-lattice tensor, up to the matrix
`w` on the physical space: the operator above the tensor equals the operator below it, up to a
change of basis `Z` on the horizontal bonds. Source: arXiv:2011.12127, lines 1556–1560. -/
def IsPulledThrough (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ) (M : MPOTensor Dv χ)
    (w : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (Z : Matrix (Fin χ × Fin Dh) (Fin Dh × Fin χ) ℂ)
    (Z' : Matrix (Fin Dh × Fin χ) (Fin χ × Fin Dh) ℂ),
    Z * Z' = 1 ∧ Z' * Z = 1 ∧ ∀ u b s,
      ∑ c, M (u, c) ⊗ₖ horizontalMatrix A c b s =
        Z * (∑ s', w s s' • ∑ c, horizontalMatrix A u c s' ⊗ₖ M (c, b)) * Z'

/-- **A matrix product operator that can be pulled through the tensor can be pulled through a
row.** Source: arXiv:2011.12127, lines 1556–1560. -/
theorem IsPulledThrough.mpo_mul_rowOperator {A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ}
    {M : MPOTensor Dv χ} {w : Matrix (Fin d) (Fin d) ℂ} (h : IsPulledThrough A M w)
    (s : Fin N → Fin d) :
    MPOTensor.mpo M N * rowOperator A s =
      ∑ s', Matrix.piKronecker (fun _ : Fin N => w) s s' •
        (rowOperator A s' * MPOTensor.mpo M N) := by
  obtain ⟨Z, Z', hZ, hZ', hpull⟩ := h
  have h2 : ∀ {L : ℕ} (P : Fin L → Matrix (Fin Dh × Fin χ) (Fin Dh × Fin χ) ℂ),
      (List.ofFn fun k => Z * P k * Z').prod = Z * (List.ofFn P).prod * Z' := fun {L} P => by
    induction L with
    | zero => simp [hZ]
    | succ L ih =>
      rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.prod_cons]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Z' Z, hZ', Matrix.one_mul]
  have h1 : ∀ P : Fin N → Matrix (Fin Dh × Fin χ) (Fin Dh × Fin χ) ℂ,
      (List.ofFn fun k => Z * P k * Z').prod.trace = (List.ofFn P).prod.trace := fun P => by
    rw [h2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hZ', Matrix.one_mul]
  ext u b
  calc (MPOTensor.mpo M N * rowOperator A s) u b
      = (List.ofFn fun k => ∑ c, M (u k, c) ⊗ₖ horizontalMatrix A c (b k) (s k)).prod.trace := by
        rw [List.prod_ofFn_sum, Matrix.trace_sum, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [trace_prod_ofFn_kronecker, MPOTensor.mpo_apply, MPOTensor.mpoMatrixEntry,
          MPOTensor.evalWord_ofFn]
        rfl
    _ = (List.ofFn fun k => ∑ s', w (s k) s' •
          ∑ c, horizontalMatrix A (u k) c s' ⊗ₖ M (c, b k)).prod.trace := by
        simp only [hpull, h1]
    _ = ∑ s' : Fin N → Fin d, (∏ k, w (s k) (s' k)) *
          (List.ofFn fun k => ∑ c, horizontalMatrix A (u k) c (s' k) ⊗ₖ M (c, b k)).prod.trace :=
        Matrix.trace_prod_ofFn_sum_smul _ _
    _ = _ := by
        rw [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.piKronecker_apply, List.prod_ofFn_sum,
          Matrix.trace_sum, Matrix.mul_apply]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [trace_prod_ofFn_kronecker, MPOTensor.mpo_apply, MPOTensor.mpoMatrixEntry,
          MPOTensor.evalWord_ofFn]
        rfl

/-- **Matrix product operator symmetries of the tensor are symmetries of the transfer operator:**
`T(O ρ O'†) = O T(ρ) O'†` for two matrix product operators that can be pulled through the tensor,
up to the same unitary `w` on the physical space. Source: arXiv:2011.12127, lines 1556–1560. -/
theorem rowTransferOperator_mpo_mul_mul_conjTranspose
    {A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ} {M : MPOTensor Dv χ} {M' : MPOTensor Dv χ'}
    {w : Matrix (Fin d) (Fin d) ℂ} (hw : wᴴ * w = 1) (h : IsPulledThrough A M w)
    (h' : IsPulledThrough A M' w) (ρ : Matrix (Fin N → Fin Dv) (Fin N → Fin Dv) ℂ) :
    rowTransferOperator A N (MPOTensor.mpo M N * ρ * (MPOTensor.mpo M' N)ᴴ) =
      MPOTensor.mpo M N * rowTransferOperator A N ρ * (MPOTensor.mpo M' N)ᴴ := by
  refine rowTransferOperator_mul_mul_conjTranspose A (W := Matrix.piKronecker fun _ => w) ?_
    h.mpo_mul_rowOperator h'.mpo_mul_rowOperator ρ
  rw [Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
  simp only [hw, Matrix.piKronecker_one]

/-- **New fixed points from old ones:** `O ρ O'†` is a fixed point of the transfer operator whenever
`ρ` is. Source: arXiv:2011.12127, line 1560. -/
theorem IsRowTransferFixedPoint.mpo_mul_mul_conjTranspose
    {A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ} {M : MPOTensor Dv χ} {M' : MPOTensor Dv χ'}
    {w : Matrix (Fin d) (Fin d) ℂ} (hw : wᴴ * w = 1) (h : IsPulledThrough A M w)
    (h' : IsPulledThrough A M' w) {ρ : Matrix (Fin N → Fin Dv) (Fin N → Fin Dv) ℂ}
    (hρ : IsRowTransferFixedPoint A N ρ) :
    IsRowTransferFixedPoint A N (MPOTensor.mpo M N * ρ * (MPOTensor.mpo M' N)ᴴ) := by
  rw [IsRowTransferFixedPoint, rowTransferOperator_mpo_mul_mul_conjTranspose hw h h', hρ]

/-- **A unique fixed point inherits the symmetry:** if every fixed point is a multiple of `ρ`,
`tr ρ ≠ 0`, and the operator `O` of a symmetry is unitary, then `O ρ O† = ρ`.
Source: arXiv:2011.12127, line 1558. -/
theorem IsRowTransferFixedPoint.mpo_mul_mul_conjTranspose_eq_self
    {A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ} {M : MPOTensor Dv χ}
    {w : Matrix (Fin d) (Fin d) ℂ} (hw : wᴴ * w = 1) (h : IsPulledThrough A M w)
    (hM : (MPOTensor.mpo M N)ᴴ * MPOTensor.mpo M N = 1)
    {ρ : Matrix (Fin N → Fin Dv) (Fin N → Fin Dv) ℂ} (hρ : IsRowTransferFixedPoint A N ρ)
    (htr : ρ.trace ≠ 0) (huniq : ∀ σ, IsRowTransferFixedPoint A N σ → ∃ c : ℂ, σ = c • ρ) :
    MPOTensor.mpo M N * ρ * (MPOTensor.mpo M N)ᴴ = ρ := by
  obtain ⟨c, hc⟩ := huniq _ (hρ.mpo_mul_mul_conjTranspose hw h h)
  have h1 : c * ρ.trace = ρ.trace := by
    rw [← smul_eq_mul, ← Matrix.trace_smul, ← hc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hM,
      Matrix.one_mul]
  rw [hc, mul_right_cancel₀ htr (h1.trans (one_mul _).symm), one_smul]

end TNLean.PEPS
