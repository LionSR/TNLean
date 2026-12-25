/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Matrix.MonomialMatrix
public import TNLean.MPS.CanonicalForm.TranslationInvariant
import QICLean.Channel.Irreducible.CollatzWielandt
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Kraus.Transfer
import TNLean.MPS.FundamentalTheorem.FixedLength.TranslationInvariantUniqueness
import QICLean.Channel.KrausMap.KrausMap

/-!
# Uniqueness of the canonical form for a nondegenerate fixed point

Theorem 7 of Pérez-García, Verstraete, Wolf, and Cirac (arXiv:quant-ph/0608197,
MPSarchive.tex lines 1002-1015) ends with the clause that for a nondegenerate `Λ` the two
canonical representations agree up to permutations and phases. Here `Λ` is the diagonal
positive matrix of condition 2 of the canonical form (lines 753-755), and nondegenerate means
that its diagonal entries are distinct.

By `MPSTensor.pgvwc07_uniqueness_of_canonical_form` the two representations satisfy
`B_i = ξ U C_i U†` with `U` unitary and `ξ ^ N = 1`. The matrices `Λ_B` and `U Λ_C U†` are both
fixed by the dual map of `B`, so they are proportional. Hence `U` intertwines two diagonal
matrices, the first of which has distinct entries, and is a permutation matrix times a diagonal
unitary matrix.

**Local fix (root of unity):** the printed clause has no factor `ξ`. It is needed already for
bond dimension one; see docs/paper-gaps/pgvwc07_ti_uniqueness_scope.tex.

## Main results

* `Matrix.exists_eq_monomial_of_diagonal_mul_eq`: a unitary matrix intertwining two diagonal
  matrices, the first with distinct entries, is monomial.
* `MPSTensor.pgvwc07_uniqueness_of_nondegenerate`: the last clause of Theorem 7.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

/-- A unitary matrix `U` with `diag(a) U = U diag(b)`, where the entries of `a` are distinct, is
a permutation matrix times a diagonal unitary matrix. -/
theorem Matrix.exists_eq_monomial_of_diagonal_mul_eq {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) {a b : n → ℂ}
    (ha : Function.Injective a) (h : Matrix.diagonal a * U = U * Matrix.diagonal b) :
    ∃ (σ : Equiv.Perm n) (φ : n → ℂ), (∀ s, ‖φ s‖ = 1) ∧ U = Matrix.monomial σ φ := by
  have hent : ∀ i j, U i j ≠ 0 → a i = b j := fun i j hij => by
    have := congrFun (congrFun h i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at this
    exact mul_left_cancel₀ hij this
  have hrow : ∀ i, ∃ j, U i j ≠ 0 := fun i => by
    by_contra! hz
    have := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) i) i
    simp [Matrix.mul_apply, hz] at this
  choose g hg using hrow
  have hginj : Function.Injective g := fun i i' hii => ha <| by
    rw [hent i _ (hg i), hent i' _ (hg i'), hii]
  let σ : Equiv.Perm n := (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)).symm
  have hσ : ∀ i j, U i j ≠ 0 → i = σ j := fun i j hij => ha <| by
    have hj : g (σ j) = j := (Equiv.ofBijective g _).apply_symm_apply j
    have := hent _ _ (hg (σ j))
    rw [hj] at this
    rw [hent i j hij, this]
  have hUeq : U = Matrix.monomial σ fun s => U (σ s) s := by
    ext i j
    rw [Matrix.monomial_apply]
    split_ifs with hij
    · rw [hij]
    · exact not_not.mp fun hne => hij (hσ i j hne)
  refine ⟨σ, fun s => U (σ s) s, fun s => ?_, hUeq⟩
  have hcol := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) s) s
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ s)] at hcol
  · rw [Matrix.star_apply, Matrix.one_apply_eq, Complex.star_def, Complex.conj_mul'] at hcol
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by exact_mod_cast hcol)
  · intro i _ hi
    rw [not_not.mp fun hne => hi (hσ i s hne), mul_zero]
  · simp

namespace MPSTensor

open MPTensor

variable {d D : ℕ}

namespace PGVWC07CanonicalFormData

variable {A : MPSTensor d D} (h : PGVWC07CanonicalFormData A)

/-- The diagonal of the direct sum `⊕_j Λ^j`, in the bond indices of the tensor. -/
private def dualDiag (Λ : ∀ k, Matrix (Fin (h.dim k)) (Fin (h.dim k)) ℂ) (a : Fin D) : ℂ :=
  Λ (h.index.symm a).1 (h.index.symm a).2 (h.index.symm a).2

private lemma diagonal_dualDiag {Λ : ∀ k, Matrix (Fin (h.dim k)) (Fin (h.dim k)) ℂ}
    (hdiag : ∀ k, (Λ k).IsDiag) :
    Matrix.diagonal (h.dualDiag Λ) =
      Matrix.reindex h.index h.index (Matrix.blockDiagonal' Λ) := by
  have hΛ : Λ = fun k => Matrix.diagonal (Λ k).diag :=
    funext fun k => ((hdiag k).diagonal_diag).symm
  conv_rhs => rw [hΛ]
  rw [Matrix.blockDiagonal'_diagonal, Matrix.reindex_apply,
    Matrix.submatrix_diagonal_equiv]
  rfl

/-- The weights of a canonical form with `∑_i A_i A_i† = c` satisfy `λ_j² = c`. -/
private lemma weight_sq_eq {c : ℂ} (hc : ∑ i, A i * (A i)ᴴ = c • 1) (k : Fin h.r) :
    (h.weight k : ℂ) ^ 2 = c := by
  have := congrFun (congrFun (h.sum_mul_conjTranspose_eq.symm.trans hc)
    (h.index ⟨k, ⟨0, h.dim_pos k⟩⟩)) (h.index ⟨k, ⟨0, h.dim_pos k⟩⟩)
  simpa [Matrix.blockDiagonal'_apply] using this

/-- If `∑_i A_i A_i† = c`, the direct sum of the matrices `Λ^j` of condition 2 is an eigenvector
of the dual map of `A` for the eigenvalue `c`. -/
private lemma sum_conjTranspose_mul_diagonal_mul
    {Λ : ∀ k, Matrix (Fin (h.dim k)) (Fin (h.dim k)) ℂ} (hdiag : ∀ k, (Λ k).IsDiag)
    (hfix : ∀ k, ∑ i, (h.blocks k i)ᴴ * Λ k * h.blocks k i = Λ k)
    {c : ℂ} (hc : ∑ i, A i * (A i)ᴴ = c • 1) :
    ∑ i, (A i)ᴴ * Matrix.diagonal (h.dualDiag Λ) * A i = c • Matrix.diagonal (h.dualDiag Λ) := by
  rw [h.diagonal_dualDiag hdiag]
  have hi : ∀ i, (A i)ᴴ * Matrix.reindex h.index h.index (Matrix.blockDiagonal' Λ) * A i =
      Matrix.reindexLinearEquiv ℂ ℂ h.index h.index
        (Matrix.blockDiagonal'AddMonoidHom _ _ ℂ fun k =>
          c • ((h.blocks k i)ᴴ * Λ k * h.blocks k i)) := fun i => by
    rw [Matrix.coe_reindexLinearEquiv, Matrix.blockDiagonal'AddMonoidHom_apply,
      h.reconstruct i, Matrix.conjTranspose_reindex]
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.blockDiagonal'_conjTranspose,
      ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    refine congrArg (fun M => Matrix.submatrix M _ _)
      (congrArg Matrix.blockDiagonal' (funext fun k => ?_))
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← sq, h.weight_sq_eq hc k]
  rw [Finset.sum_congr rfl fun i _ => hi i, ← map_sum, ← map_sum, Matrix.coe_reindexLinearEquiv,
    Matrix.blockDiagonal'AddMonoidHom_apply, Matrix.reindex_apply, Matrix.reindex_apply]
  have hsum : (∑ i, fun k => c • ((h.blocks k i)ᴴ * Λ k * h.blocks k i)) = c • Λ :=
    funext fun k => by simp only [Finset.sum_apply, ← Finset.smul_sum, hfix k, Pi.smul_apply]
  rw [hsum, Matrix.blockDiagonal'_smul]
  rfl

private lemma posDef_diagonal_dualDiag {Λ : ∀ k, Matrix (Fin (h.dim k)) (Fin (h.dim k)) ℂ}
    (hpos : ∀ k, (Λ k).PosDef) : (Matrix.diagonal (h.dualDiag Λ)).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun _ => (hpos _).diag_pos

end PGVWC07CanonicalFormData

/-- **Uniqueness of the canonical form for nondegenerate `Λ`.** PGVWC07
(arXiv:quant-ph/0608197, Theorem 7, MPSarchive.tex lines 1002-1015), last clause, with the root
of unity `ξ` of `pgvwc07_uniqueness_of_canonical_form`.

Let `B` and `C` be translation-invariant canonical representations of the same nonzero state on
`N > 2 L₀ + D⁴` sites, and let `B` satisfy condition C1 at length `L₀`. If the positive diagonal
matrix `Λ` of condition 2 for `B` has distinct diagonal entries, then
`B_i = ξ P C_i P†`, where `ξ ^ N = 1` and `P` is a permutation matrix times a diagonal unitary
matrix. Condition C1 leaves `B` with one block; the matrix `Λ` of this block is unique up to a
positive factor. -/
theorem pgvwc07_uniqueness_of_nondegenerate {B C : MPSTensor d D} {L₀ N : ℕ}
    (hB : PGVWC07CanonicalFormData B) (hC : IsPGVWC07CanonicalForm C)
    (hC1 : Kraus.IsNBlkInjective B L₀)
    (hN : 2 * L₀ + D ^ 4 < N)
    (hstate : ∀ σ : Fin N → Fin d, mpv B σ = mpv C σ)
    (hnonzero : ∃ σ : Fin N → Fin d, mpv B σ ≠ 0)
    (hnondeg : ∀ k, ∃ Λ : Matrix (Fin (hB.dim k)) (Fin (hB.dim k)) ℂ,
      Λ.PosDef ∧ Λ.IsDiag ∧ ∑ i, (hB.blocks k i)ᴴ * Λ * hB.blocks k i = Λ ∧
        Function.Injective Λ.diag) :
    ∃ (σ : Equiv.Perm (Fin D)) (φ : Fin D → ℂ) (ξ : ℂ), (∀ a, ‖φ a‖ = 1) ∧ ‖ξ‖ = 1 ∧ ξ ^ N = 1 ∧
      ∀ i, B i = ξ • (Matrix.monomial σ φ * C i * (Matrix.monomial σ φ)ᴴ) := by
  classical
  obtain ⟨U, ξ, hξ, hξN, hconj⟩ :=
    pgvwc07_uniqueness_of_canonical_form ⟨hB⟩ hC hC1 hN hstate hnonzero
  obtain ⟨hC⟩ := hC
  have : NeZero D := by
    obtain ⟨σ₀, hσ₀⟩ := hnonzero
    exact ⟨fun hD => hσ₀ (by subst hD; simp [mpv, coeff, Matrix.trace])⟩
  obtain ⟨V, hV⟩ := U
  simp only at hconj
  have hVV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hVV' : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hξξ : starRingEnd ℂ ξ * ξ = 1 := by rw [Complex.conj_mul', hξ]; simp
  choose ΛB hBpos hBdiag hBfix hBinj using hnondeg
  choose ΛC hCpos hCdiag hCfix using hC.dual_fixedPoint
  obtain ⟨lam, hlam, -, hBsum⟩ := hB.exists_weight_sum_mul_conjTranspose_eq_of_isNBlkInjective hC1
  have hCsum : ∑ i, C i * (C i)ᴴ = ((lam : ℂ) ^ 2) • 1 := by
    have hi : ∀ i, C i * (C i)ᴴ = Vᴴ * (B i * (B i)ᴴ) * V := fun i => by
      have hBB : B i * (B i)ᴴ = V * C i * Vᴴ * (V * C i * Vᴴ)ᴴ := by
        rw [hconj i, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Complex.star_def, mul_comm ξ, hξξ, one_smul]
      rw [hBB]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        hVV', Matrix.mul_one]
      simp only [← Matrix.mul_assoc Vᴴ V, hVV', Matrix.one_mul]
    rw [Finset.sum_congr rfl fun i _ => hi i, ← Finset.sum_mul, ← Finset.mul_sum, hBsum,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVV']
  set ΛB' := Matrix.diagonal (hB.dualDiag ΛB)
  set ΛC' := Matrix.diagonal (hC.dualDiag ΛC)
  have hBeig := hB.sum_conjTranspose_mul_diagonal_mul hBdiag hBfix hBsum
  have hCeig := hC.sum_conjTranspose_mul_diagonal_mul hCdiag hCfix hCsum
  -- `V Λ_C V†` is another positive eigenvector of the dual map of `B`.
  have hVeig : ∑ i, (B i)ᴴ * (V * ΛC' * Vᴴ) * B i = ((lam : ℂ) ^ 2) • (V * ΛC' * Vᴴ) := by
    have hi : ∀ i, (B i)ᴴ * (V * ΛC' * Vᴴ) * B i = V * ((C i)ᴴ * ΛC' * C i) * Vᴴ := fun i => by
      rw [hconj i, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Complex.star_def, hξξ, one_smul]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc Vᴴ V, hVV', Matrix.one_mul]
    rw [Finset.sum_congr rfl fun i _ => hi i, ← Finset.sum_mul, ← Finset.mul_sum, hCeig,
      Matrix.mul_smul, Matrix.smul_mul]
  have hVpos : (V * ΛC' * Vᴴ).PosDef :=
    (Matrix.IsUnit.posDef_star_right_conjugate_iff
      (IsUnit.of_mul_eq_one _ hVV)).mpr (hC.posDef_diagonal_dualDiag hCpos)
  have hirr : IsIrreducibleMap (Kraus.mapLM fun i => (B i)ᴴ) :=
    Kraus.isIrreducibleMap_mapLM_conjTranspose B
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B
        (Kraus.isIrreducibleFamily_of_isIrreducibleAction B
          (isIrreducibleAction_of_isNBlkInjective hC1)))
  obtain ⟨c, hc⟩ := eigenvector_eq_smul_of_irreducible_positive
    (Kraus.mapLM fun i => (B i)ᴴ) (Kraus.isPositiveMap_mapLM _) hirr (sq_nonneg lam) hVpos
    (Z := ΛB')
    (by simpa only [Kraus.mapLM_apply, Kraus.map, Matrix.conjTranspose_conjTranspose,
      Complex.ofReal_pow] using hVeig)
    (by simpa only [Kraus.mapLM_apply, Kraus.map, Matrix.conjTranspose_conjTranspose,
      Complex.ofReal_pow] using hBeig)
  have hinter : ΛB' * V = V * Matrix.diagonal (c • hC.dualDiag ΛC) := by
    rw [hc, Matrix.diagonal_smul, Matrix.smul_mul, Matrix.mul_assoc, hVV', Matrix.mul_one,
      Matrix.mul_smul]
  -- Condition C1 leaves one block, so the entries of `Λ_B` on the whole bond space are distinct.
  have hinj : Function.Injective (hB.dualDiag ΛB) := fun a b hab => by
    apply hB.index.symm.injective
    have hk : (hB.index.symm a).1 = (hB.index.symm b).1 := by
      by_contra hne
      exact hB.not_isNBlkInjective_of_ne hne L₀ hC1
    simp only [PGVWC07CanonicalFormData.dualDiag] at hab
    generalize hB.index.symm a = p at hk hab
    generalize hB.index.symm b = q at hk hab
    obtain ⟨k, x⟩ := p
    obtain ⟨k', y⟩ := q
    obtain rfl : k = k' := hk
    exact congrArg _ (hBinj k hab)
  obtain ⟨σ, φ, hφ, rfl⟩ := Matrix.exists_eq_monomial_of_diagonal_mul_eq hV hinj hinter
  exact ⟨σ, φ, ξ, hφ, hξ, hξN, hconj⟩

end MPSTensor
