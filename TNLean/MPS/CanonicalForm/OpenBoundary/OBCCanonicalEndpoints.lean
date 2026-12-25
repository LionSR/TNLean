/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.OpenBoundary.OBCCanonicalConfigurations
public import TNLean.MPS.Tensor.VaryingBond.MinimalCutRepresentationFactorization
import QICLean.Spectral.Eigenvalue.CompactSVD

/-!
# Endpoint normalizations of OBC cut factors

For a normalized state, fixing the endpoint basis vectors to one and to
the physical state gives unit prefix Grams and row-coisometric suffix
factors at both endpoints. These are derived endpoint identities, not
additional density or canonical-form assumptions.

Source: PGVWC07, arXiv:quant-ph/0608197, Theorem thm:OBC-Vidal,
condition 3 and normalization in the proof of free-OBC, lines 431--458
and 511--522.

It also contains the following results.

* `MPSPreparation.exists_weightedSchmidtCutBasis`, `MPSPreparation.exists_canonicalCutBasisFamily`:
  weighted Schmidt bases at the physical cuts of an open chain.
-/

@[expose] public section

open ManyBody (interval cutMatrix cutRank RegionConfig ComplConfig)

section OBCCanonicalEndpoints

open Matrix
open scoped BigOperators

namespace MPSPreparation

variable {d N : ℕ} (ψ : (Fin N → Fin d) → ℂ) (hψ : ψ ≠ 0)
    (B : ∀ k, Module.Basis (Fin (cutRank (interval N 0 k) ψ)) ℂ (cutColumnSpace ψ k))

include hψ

/-- The fixed initial cut vector has unit Gram matrix.
Source: PGVWC07, Theorem thm:OBC-Vidal, condition 3. -/
theorem cutPrefixMatrix_zero_gram (hB0 : ∀ q, (B 0 q).val = 1) :
    (cutPrefixMatrix ψ B 0)ᴴ * cutPrefixMatrix ψ B 0 = 1 := by
  classical
  let : IsEmpty {s : Fin N // s ∈ interval N 0 0} :=
    ⟨fun s ↦ Nat.not_lt_zero _ (ManyBody.mem_interval_zero_iff.mp s.property)⟩
  let : Unique (Fin (cutRank (interval N 0 0) ψ)) :=
    Equiv.unique (finCongr ((MPSPreparation.cutRank_zero_eq_one hψ)))
  ext q r
  have hqr : q = r := Subsingleton.elim _ _
  subst r
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, cutPrefixMatrix_zero ψ B hB0]

/-- The fixed final cut vector is normalized with the physical state.
Source: PGVWC07, Theorem thm:OBC-Vidal, condition 3. -/
theorem cutPrefixMatrix_last_gram (hBN : ∀ q, (B N q).val = fullCutVector ψ)
    (hnorm : ∑ σ, star (ψ σ) * ψ σ = 1) :
    (cutPrefixMatrix ψ B N)ᴴ * cutPrefixMatrix ψ B N = 1 := by
  classical
  let : Unique (Fin (cutRank (interval N 0 N) ψ)) :=
    Equiv.unique (finCongr ((MPSPreparation.cutRank_self_eq_one hψ)))
  ext q r
  have hqr : q = r := Subsingleton.elim _ _
  subst r
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cutPrefixMatrix, hBN,
    Matrix.one_apply_eq]
  change (∑ u, star (ψ (finalCutPrefixEquiv d N u)) * ψ (finalCutPrefixEquiv d N u)) = 1
  rw [Fintype.sum_equiv (finalCutPrefixEquiv d N) _ (fun σ ↦ star (ψ σ) * ψ σ)
    (fun _ ↦ rfl)]
  exact hnorm

/-- The final suffix factor is a row coisometry because the endpoint
cut basis is the complete physical coefficient vector.
Source: PGVWC07, Theorem thm:OBC-Vidal, conditions 1 and 3. -/
theorem cutSuffixMatrix_last_coisometry (hBN : ∀ q, (B N q).val = fullCutVector ψ) :
    cutSuffixMatrix ψ B N * (cutSuffixMatrix ψ B N)ᴴ = 1 := by
  classical
  let : IsEmpty {s : Fin N // s ∉ interval N 0 N} :=
    ⟨fun s ↦ (not_le_of_gt s.val.isLt) (ManyBody.notMem_interval_zero_iff.mp s.property)⟩
  let : Unique (Fin (cutRank (interval N 0 N) ψ)) :=
    Equiv.unique (finCongr ((MPSPreparation.cutRank_self_eq_one hψ)))
  ext q r
  have hqr : q = r := Subsingleton.elim _ _
  subst r
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, cutSuffixMatrix_last ψ B hBN]

/-- The initial suffix factor is a row coisometry exactly because the
actual physical state is normalized.
Source: PGVWC07, normalization in the proof of free-OBC, lines 511--522. -/
theorem cutSuffixMatrix_zero_coisometry (hB0 : ∀ q, (B 0 q).val = 1)
    (hnorm : ∑ σ, star (ψ σ) * ψ σ = 1) :
    cutSuffixMatrix ψ B 0 * (cutSuffixMatrix ψ B 0)ᴴ = 1 := by
  classical
  let : IsEmpty {s : Fin N // s ∈ interval N 0 0} :=
    ⟨fun s ↦ Nat.not_lt_zero _ (ManyBody.mem_interval_zero_iff.mp s.property)⟩
  let : Unique (Fin (cutRank (interval N 0 0) ψ)) :=
    Equiv.unique (finCongr ((MPSPreparation.cutRank_zero_eq_one hψ)))
  have hG : ∀ q v, cutSuffixMatrix ψ B 0 q v = ψ (initialCutSuffixEquiv d N v) := by
    intro q v
    have h := congrArg (fun M ↦ M (default : RegionConfig (fun _ : Fin N ↦ Fin d)
        (interval N 0 0)) v)
      (cutMatrix_eq_prefix_mul_suffix ψ B 0)
    simp only [Matrix.mul_apply, cutPrefixMatrix_zero ψ B hB0, one_mul,
      Fintype.sum_unique] at h
    have hq : (default : Fin (cutRank (interval N 0 0) ψ)) = q := Subsingleton.elim _ _
    rw [hq] at h
    exact h.symm.trans
        (by simp [ManyBody.cutMatrix_apply, cutEquiv_symm_interval_zero, initialCutSuffixEquiv])
  ext q r
  have hqr : q = r := Subsingleton.elim _ _
  subst r
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hG, Matrix.one_apply_eq]
  rw [Fintype.sum_equiv (initialCutSuffixEquiv d N) _ (fun σ ↦ ψ σ * star (ψ σ))
    (fun _ ↦ rfl)]
  simpa only [mul_comm] using hnorm

end MPSPreparation

end OBCCanonicalEndpoints

section OBCCanonicalCutBases

/-!
## Weighted Schmidt bases at the physical cuts of an open chain

At each cut, retain the strictly positive singular values of the actual
physical coefficient matrix. Its weighted left singular vectors form a
basis of the cut column space, with positive diagonal Gram matrix. The
coordinates of the physical coefficient columns in this basis are the
right coisometry of that same compact singular-value decomposition.

These choices supply the two simultaneous normalizations needed for the
open-boundary canonical form, without any supplied bond density.

Source: PGVWC07, arXiv:quant-ph/0608197, Theorem thm:OBC-Vidal and its
Schmidt construction, lines 431--458 of Papers/quant-ph_0608197/MPSarchive.tex.

### Simultaneous weighted Schmidt cut bases with exact endpoints

Weighted compact Schmidt bases are chosen independently at all interior
cuts. At the endpoints their vectors are fixed to one and to the actual
normalized state. The resulting prefix Gram matrices are strictly positive
diagonal, and all suffix factors are row-coisometric simultaneously.

Source: PGVWC07, arXiv:quant-ph/0608197, Theorem thm:OBC-Vidal,
conditions 1--3 and the successive Schmidt construction, lines 431--458.
-/

section

open Matrix
open scoped BigOperators ComplexOrder
open ManyBody (interval cutMatrix cutRank RegionConfig ComplConfig)

namespace MPSPreparation

/-- The actual compact singular-value decomposition supplies a cut-space
basis whose weighted prefix Gram matrix is positive diagonal and whose
suffix coordinates are row-coisometric. No density matrix is an input.
Source: PGVWC07, Theorem thm:OBC-Vidal, lines 431--458. -/
theorem exists_weightedSchmidtCutBasis {d N : ℕ} (ψ : (Fin N → Fin d) → ℂ) (k : ℕ) :
    ∃ B : Module.Basis (Fin (cutRank (interval N 0 k) ψ)) ℂ (cutColumnSpace ψ k),
    ∃ s : Fin (cutRank (interval N 0 k) ψ) → ℝ,
      (∀ q, 0 < s q) ∧
      (let F : Matrix (RegionConfig (fun _ : Fin N ↦ Fin d) (interval N 0 k)) (Fin (cutRank
          (interval N 0 k) ψ)) ℂ :=
        fun u q ↦ (B q).val u
       Fᴴ * F = Matrix.diagonal (fun q ↦ ((s q : ℂ) ^ 2))) ∧
      (let G : Matrix (Fin (cutRank (interval N 0 k) ψ)) (ComplConfig (fun _ : Fin N ↦ Fin d)
          (interval N 0 k)) ℂ :=
        fun q v ↦ B.repr
          ⟨(cutMatrix (interval N 0 k) ψ).col v, Submodule.subset_span ⟨v, rfl⟩⟩ q
       G * Gᴴ = 1) := by
  classical
  let M := cutMatrix (interval N 0 k) ψ
  let S := Classical.choice (Matrix.exists_compactSVD M)
  let F := S.Vᴴ * S.diagonal
  have hM : M = F * S.U := S.factorization_diagonal
  have hF : F = M * S.Uᴴ := by
    refine Eq.trans ?_ (congrArg (· * S.Uᴴ) hM).symm
    simp only [Matrix.mul_assoc, S.U_mul_conjTranspose, Matrix.mul_one]
  have hmem (q) : F.col q ∈ cutColumnSpace ψ k := by
    rw [cutColumnSpace, ← Matrix.range_mulVecLin]
    exact ⟨S.Uᴴ.col q, by rw [hF, Matrix.col_mul_eq_mulVec_col]; rfl⟩
  let b : Fin (cutRank (interval N 0 k) ψ) → cutColumnSpace ψ k := fun q ↦ ⟨F.col q, hmem q⟩
  have hTF : S.inverseDiagonal * S.V * F = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.V, S.V_mul_conjTranspose, Matrix.one_mul,
      S.inverseDiagonal_mul_diagonal]
  have hinj : Function.Injective F.mulVec := fun x y hxy ↦ by
    simpa only [Matrix.mulVec_mulVec, hTF, Matrix.one_mulVec] using
      congrArg (S.inverseDiagonal * S.V).mulVec hxy
  have hli : LinearIndependent ℂ b := LinearIndependent.of_comp (cutColumnSpace ψ k).subtype
    (Matrix.mulVec_injective_iff.mp hinj)
  let B := basisOfLinearIndependentOfCardEqFinrank' b hli
    (by simp only [Fintype.card_fin, finrank_cutColumnSpace])
  have hB (q) : (B q).val = F.col q := by
    simp only [B, coe_basisOfLinearIndependentOfCardEqFinrank', b]
  have hrepr (v) : B.equivFun ⟨M.col v, Submodule.subset_span ⟨v, rfl⟩⟩ = S.U.col v := by
    let c : Fin (cutRank (interval N 0 k) ψ) → ℂ := S.U.col v
    refine ((B.equivFun.symm_apply_eq (x := c)).mp ?_).symm
    rw [B.equivFun_symm_apply]
    apply Subtype.val_injective
    funext u
    simp only [Submodule.coe_sum, Submodule.coe_smul, hB, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.col_apply]
    rw [congrFun (congrFun hM u) v, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
  refine ⟨B, S.singularValues, S.singularValues_pos, ?_, ?_⟩
  · intro F₀
    rw [show F₀ = F from funext fun u ↦ funext fun q ↦ congrFun (hB q) u]
    change (S.Vᴴ * S.diagonal)ᴴ * (S.Vᴴ * S.diagonal) = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc S.V, S.V_mul_conjTranspose, Matrix.one_mul,
      S.diagonal_posDef.isHermitian.eq, Matrix.CompactSVD.diagonal, Matrix.diagonal_mul_diagonal]
    simp only [pow_two]
    rfl
  · intro G₀
    rw [show G₀ = S.U from funext fun q ↦ funext fun v ↦ congrFun (hrepr v) q]
    exact S.U_mul_conjTranspose

end MPSPreparation

end

section

open Matrix
open scoped BigOperators ComplexOrder
open ManyBody (interval cutMatrix cutRank RegionConfig ComplConfig)

namespace MPSPreparation

/-- A normalized nonzero chain of positive length has a simultaneous
family of physical cut bases with exact endpoint vectors, positive diagonal
prefix Grams and row-coisometric suffix factors. The densities and their
positivity are constructed from the actual coefficient tensor.
Source: PGVWC07, Theorem thm:OBC-Vidal, lines 431--458. -/
theorem exists_canonicalCutBasisFamily {d N : ℕ} (hN : 0 < N)
    (ψ : (Fin N → Fin d) → ℂ)
    (hnorm : ∑ σ, star (ψ σ) * ψ σ = 1) :
    ∃ B : ∀ k, Module.Basis (Fin (cutRank (interval N 0 k) ψ)) ℂ (cutColumnSpace ψ k),
      (∀ q, (B 0 q).val = 1) ∧ (∀ q, (B N q).val = fullCutVector ψ) ∧
      ∀ k,
        (∃ lam : Fin (cutRank (interval N 0 k) ψ) → ℝ,
          (∀ q, 0 < lam q) ∧
          (cutPrefixMatrix ψ B k)ᴴ * cutPrefixMatrix ψ B k =
            Matrix.diagonal (fun q ↦ (lam q : ℂ))) ∧
        cutSuffixMatrix ψ B k * (cutSuffixMatrix ψ B k)ᴴ = 1 := by
  classical
  have hψ : ψ ≠ 0 := by
    intro hzero
    simp only [hzero, Pi.zero_apply, star_zero, zero_mul, Finset.sum_const_zero] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨E, hE0, hEN⟩ := exists_cutBasisFamily_with_endpoints ψ hψ hN
  choose C s hs hGram hG using fun k ↦ exists_weightedSchmidtCutBasis ψ k
  let B : ∀ k, Module.Basis (Fin (cutRank (interval N 0 k) ψ)) ℂ (cutColumnSpace ψ k) := fun k ↦
    if h0 : k = 0 then by subst k; exact E 0
    else if hlast : k = N then by subst k; exact E N
    else C k
  have hB0 : ∀ q, (B 0 q).val = 1 := by
    intro q
    simpa only [B, dite_eq_left rfl] using hE0 q
  have hBN : ∀ q, (B N q).val = fullCutVector ψ := by
    intro q
    simpa only [B, hN.ne', ↓reduceDIte] using hEN q
  refine ⟨B, hB0, hBN, ?_⟩
  intro k
  by_cases h0 : k = 0
  · subst k
    refine ⟨⟨fun _ ↦ 1, fun _ ↦ one_pos, ?_⟩,
      cutSuffixMatrix_zero_coisometry ψ hψ B hB0 hnorm⟩
    simpa only [Complex.ofReal_one, Matrix.diagonal_one] using
      cutPrefixMatrix_zero_gram ψ hψ B hB0
  by_cases hlast : k = N
  · subst k
    refine ⟨⟨fun _ ↦ 1, fun _ ↦ one_pos, ?_⟩,
      cutSuffixMatrix_last_coisometry ψ hψ B hBN⟩
    simpa only [Complex.ofReal_one, Matrix.diagonal_one] using
      cutPrefixMatrix_last_gram ψ hψ B hBN hnorm
  have hBk : B k = C k := by simp only [B, h0, hlast, ↓reduceDIte]
  have hP : cutPrefixMatrix ψ B k = cutPrefixMatrix ψ C k := by
    unfold cutPrefixMatrix
    rw [hBk]
  have hS : cutSuffixMatrix ψ B k = cutSuffixMatrix ψ C k := by
    unfold cutSuffixMatrix
    rw [hBk]
  refine ⟨⟨fun q ↦ s k q ^ 2, fun q ↦ sq_pos_of_pos (hs k q), ?_⟩, ?_⟩
  · rw [hP]
    have h := hGram k
    simp only [← Complex.ofReal_pow] at h
    exact h
  · rw [hS]
    exact hG k

end MPSPreparation

end

end OBCCanonicalCutBases
