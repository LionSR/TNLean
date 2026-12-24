/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.OpenBoundary.OBCCanonicalRecurrences
public import TNLean.MPS.CanonicalForm.OpenBoundary.OBCCanonicalPhysicalRanks
public import TNLean.MPS.Preparation.Sequential.SequentialResources

/-!
# Canonical form of open-boundary matrix product states

This file packages and completes Theorem `thm:OBC-Vidal` (Theorem 1, completeness and canonical
form of open-boundary matrix product states) and its three immediate consequences from
Pérez-García, Verstraete, Wolf, and Cirac (arXiv:quant-ph/0608197, lines 431--459 of
`Papers/quant-ph_0608197/MPSarchive.tex`):

1. **Canonical gauge predicate (`OBCChainTensor.IsCanonicalForm`)**: right-canonical site
   matrices `∑_i A_m^i (A_m^i)^† = 1`, left transfer recursion
   `∑_i (A_m^i)^† Λ_m A_m^i = Λ_{m+1}`, and strictly positive unit-trace diagonal bond weights
   `Λ_k = diag(lam k)` with trivial scalar boundaries `Λ_0 = Λ_N = 1`.
2. **Existence for any cut-rank bound and for `D = d^{⌊N/2⌋}`**:
   `OBCChainTensor.exists_isCanonicalForm_of_cutRank_le`,
   `OBCChainTensor.exists_isCanonicalForm_pow_half`, and the characterization
   `MPSPreparation.exists_isCanonicalForm_iff_cutRank_le` (building on
   `OBCChainTensor.exists_canonical_coeff_eq` and `OBCChainTensor.withBondBound`).
3. **Reduced density operators and cut Schmidt decompositions** (lines 454--456):
   for every cut `k`, rescaling the physical prefix matrix by `Λ_k^{-1/2}` yields a column
   isometry `V_k = A.schmidtLeftMatrix lam k` such that the cut matrix factors as
   `V_k Λ_k^{1/2} G_k`, the regional reduced density operator satisfies
   `ρ_k = V_k Λ_k V_k^†`, and the multiset of nonzero eigenvalues of `ρ_k` equals the multiset
   of diagonal entries `lam k`.
4. **Uniqueness up to permutations and degeneracies in the Schmidt decomposition** (lines
   453--454): any two canonical forms `(A, lamA)` and `(B, lamB)` of the same state have equal
   bond dimensions, identical bond-weight multisets, and unitary bond maps `U_k` (with trivial
   endpoints `U_0 = 1`, `U_N = 1`) satisfying `U_k^† Λ_{A,k} U_k = Λ_{B,k}`,
   `U_k α β ≠ 0 → lamA k α = lamB k β`, and `B_m^i = U_m^† A_m^i U_{m+1}`.

## References

* Pérez-García, Verstraete, Wolf, Cirac, *Matrix product state representations*,
  arXiv:quant-ph/0608197, Theorem `thm:OBC-Vidal` and following remarks, lines 431--459 of
  `Papers/quant-ph_0608197/MPSarchive.tex`.
-/

@[expose] public section

open ManyBody (interval cutMatrix cutRank RegionConfig ComplConfig regionState)
open Matrix
open scoped BigOperators Matrix ComplexOrder

namespace OBCChainTensor

section Predicate

variable {d D N : ℕ}

/-- **Open-boundary canonical form** (arXiv:quant-ph/0608197, Theorem `thm:OBC-Vidal`,
gauge conditions 1--3, lines 431--450): an open-boundary chain `A` together with strictly
positive real bond weights `lam k : Fin (A.bondDim k) → ℝ` (forming the diagonal matrices
`Λ_k = diag(lam k)`) satisfying:
1. right-canonical site normalization `∑_i A_m^i (A_m^i)^† = 1` for every site `m`;
2. left transfer recursion `∑_i (A_m^i)^† Λ_m A_m^i = Λ_{m+1}` for every site `m`;
3. strict positivity `0 < lam k α` and unit trace `∑_α lam k α = 1` at every cut `k`.

The endpoint conditions `Λ_0 = 1` and `Λ_N = 1`, positive definiteness, full rank, and unit
trace of `Λ_k` follow immediately from `A.left_dim`, `A.right_dim`, `pos`, and `sum_eq_one`. -/
structure IsCanonicalForm (A : OBCChainTensor d D N)
    (lam : ∀ k : Fin (N + 1), Fin (A.bondDim k) → ℝ) : Prop where
  /-- Gauge condition 1: every site satisfies `∑_i A_m^i (A_m^i)^† = 1`. -/
  right_canonical : ∀ m : Fin N, ∑ i : Fin d, A.tensor m i * (A.tensor m i)ᴴ = 1
  /-- Gauge condition 2: the left transfer map sends `Λ_m` to `Λ_{m+1}`. -/
  left_transfer : ∀ m : Fin N,
    ∑ i : Fin d,
      (A.tensor m i)ᴴ * Matrix.diagonal (fun α => (lam m.castSucc α : ℂ)) * A.tensor m i =
        Matrix.diagonal (fun α => (lam m.succ α : ℂ))
  /-- Gauge condition 3 (positivity): every diagonal bond weight is strictly positive. -/
  pos : ∀ (k : Fin (N + 1)) (α : Fin (A.bondDim k)), 0 < lam k α
  /-- Gauge condition 3 (normalization): the bond weights at every cut sum to one. -/
  sum_eq_one : ∀ k : Fin (N + 1), ∑ α : Fin (A.bondDim k), lam k α = 1

namespace IsCanonicalForm

variable {A : OBCChainTensor d D N} {lam : ∀ k : Fin (N + 1), Fin (A.bondDim k) → ℝ}

/-- Every diagonal bond density `Λ_k` of a canonical form is positive definite
(arXiv:quant-ph/0608197, Theorem `thm:OBC-Vidal`, condition 3, lines 439--441). -/
theorem posDef (hA : A.IsCanonicalForm lam) (k : Fin (N + 1)) :
    (Matrix.diagonal (fun α => (lam k α : ℂ))).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun α => Complex.zero_lt_real.mpr (hA.pos k α)

/-- Every diagonal bond density `Λ_k` of a canonical form has full rank `A.bondDim k`
(arXiv:quant-ph/0608197, Theorem `thm:OBC-Vidal`, condition 3, lines 439--441). -/
theorem rank_diagonal (hA : A.IsCanonicalForm lam) (k : Fin (N + 1)) :
    (Matrix.diagonal (fun α => (lam k α : ℂ))).rank = A.bondDim k := by
  classical
  rw [Matrix.rank_diagonal]
  have hne : ∀ α : Fin (A.bondDim k), (lam k α : ℂ) ≠ 0 :=
    fun α => Complex.ofReal_ne_zero.mpr (hA.pos k α).ne'
  simp [hne]

/-- Every diagonal bond density `Λ_k` of a canonical form has trace one
(arXiv:quant-ph/0608197, Theorem `thm:OBC-Vidal`, condition 3, lines 439--441). -/
theorem trace_diagonal (hA : A.IsCanonicalForm lam) (k : Fin (N + 1)) :
    (Matrix.diagonal (fun α => (lam k α : ℂ))).trace = 1 := by
  rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hA.sum_eq_one k, Complex.ofReal_one]

/-- The left endpoint density `Λ_0` equals `1`
(arXiv:quant-ph/0608197, Theorem `thm:OBC-Vidal`, condition 3, line 439). -/
theorem diagonal_zero (hA : A.IsCanonicalForm lam) :
    Matrix.diagonal (fun α => (lam 0 α : ℂ)) = 1 := by
  let : Unique (Fin (A.bondDim 0)) := Equiv.unique (finCongr A.left_dim)
  have h1 : ∀ α : Fin (A.bondDim 0), (lam 0 α : ℂ) = 1 := fun α => by
    have hsum := hA.sum_eq_one 0
    rw [Fintype.sum_unique, Subsingleton.elim default α] at hsum
    exact_mod_cast hsum
  simp [h1]

/-- The right endpoint density `Λ_N` equals `1`
(arXiv:quant-ph/0608197, Theorem `thm:OBC-Vidal`, condition 3, line 439). -/
theorem diagonal_last (hA : A.IsCanonicalForm lam) :
    Matrix.diagonal (fun α => (lam (Fin.last N) α : ℂ)) = 1 := by
  let : Unique (Fin (A.bondDim (Fin.last N))) := Equiv.unique (finCongr A.right_dim)
  have h1 : ∀ α : Fin (A.bondDim (Fin.last N)), (lam (Fin.last N) α : ℂ) = 1 := fun α => by
    have hsum := hA.sum_eq_one (Fin.last N)
    rw [Fintype.sum_unique, Subsingleton.elim default α] at hsum
    exact_mod_cast hsum
  simp [h1]

/-- In canonical form, the Gram matrix of the physical prefix factor at cut `k` is `Λ_k`
(arXiv:quant-ph/0608197, Theorem `thm:OBC-Vidal`, conditions 2--3, lines 437--456). -/
theorem physicalPrefixMatrix_gram (hA : A.IsCanonicalForm lam) (k : Fin (N + 1)) :
    (A.physicalPrefixMatrix k)ᴴ * A.physicalPrefixMatrix k =
      Matrix.diagonal (fun α => (lam k α : ℂ)) :=
  A.physicalPrefixMatrix_gram_eq_density
    (fun j => Matrix.diagonal (fun α => (lam j α : ℂ))) hA.diagonal_zero hA.left_transfer k

/-- In canonical form, the physical suffix factor at every cut `k` is row-coisometric
(arXiv:quant-ph/0608197, Theorem `thm:OBC-Vidal`, condition 1, lines 436--456). -/
theorem physicalSuffixMatrix_coisometry (hA : A.IsCanonicalForm lam) (k : Fin (N + 1)) :
    A.physicalSuffixMatrix k * (A.physicalSuffixMatrix k)ᴴ = 1 :=
  OBCChainTensor.physicalSuffixMatrix_coisometry A hA.right_canonical k

/-- Every bond dimension of a canonical open-boundary chain equals the physical cut rank at that
cut (arXiv:quant-ph/0608197, lines 454--458). -/
theorem bondDim_eq_cutRank (hA : A.IsCanonicalForm lam) (k : Fin (N + 1)) :
    A.bondDim k = cutRank (interval N 0 k.val) A.coeff :=
  A.bondDim_eq_cutRank_of_canonical (fun j => Matrix.diagonal (fun α => (lam j α : ℂ)))
    hA.diagonal_zero hA.left_transfer hA.posDef hA.right_canonical k

/-- Every open-boundary chain in canonical form represents a normalized state
(arXiv:quant-ph/0608197, Theorem `thm:OBC-Vidal`, conditions 2--3, lines 437--441). -/
theorem star_coeff_dotProduct_self (hA : A.IsCanonicalForm lam) :
    star A.coeff ⬝ᵥ A.coeff = 1 := by
  have hgram := (hA.physicalPrefixMatrix_gram (Fin.last N)).trans hA.diagonal_last
  let a : Fin (A.bondDim (Fin.last N)) := ⟨0, by rw [A.right_dim]; exact Nat.one_pos⟩
  have ha := congrFun (congrFun hgram a) a
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    OBCChainTensor.physicalPrefixMatrix_last] at ha
  change ∑ σ, star (A.coeff σ) * A.coeff σ = 1
  exact (Fintype.sum_equiv (MPSPreparation.finalCutPrefixEquiv d N)
    (fun u => star (A.coeff (MPSPreparation.finalCutPrefixEquiv d N u)) *
      A.coeff (MPSPreparation.finalCutPrefixEquiv d N u))
    (fun σ => star (A.coeff σ) * A.coeff σ) (fun _ => rfl)).symm.trans ha

end IsCanonicalForm

end Predicate

section Existence

variable {d D N : ℕ}

/-- **Open-boundary canonical form under any cut-rank bound** (arXiv:quant-ph/0608197,
Theorem `thm:OBC-Vidal` and lines 456--458): every normalized state `ψ` on `N ≥ 1` sites whose
cut ranks are all at most `D` has an exact open-boundary canonical form of common bond bound `D`
whose bond dimensions equal the cut ranks. -/
theorem exists_isCanonicalForm_of_cutRank_le (hN : 0 < N) {ψ : (Fin N → Fin d) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1)
    (hD : ∀ k : Fin (N + 1), cutRank (interval N 0 k.val) ψ ≤ D) :
    ∃ (A : OBCChainTensor d D N) (lam : ∀ k : Fin (N + 1), Fin (A.bondDim k) → ℝ),
      A.coeff = ψ ∧ (∀ k, A.bondDim k = cutRank (interval N 0 k.val) ψ) ∧
        A.IsCanonicalForm lam := by
  obtain ⟨B, Λ, hcoeff, hbond, hright, hleft, -, -, hΛ⟩ :=
    OBCChainTensor.exists_canonical_coeff_eq hN ψ hψ
  have hbound : ∀ k, B.bondDim k ≤ D := fun k => (hbond k).trans_le (hD k)
  let A : OBCChainTensor d D N := B.withBondBound hbound
  choose lam hpos hdiag using fun k => (hΛ k).2.1
  have hsum : ∀ k, ∑ α : Fin (A.bondDim k), lam k α = 1 := fun k => by
    have htr : (Λ k).trace = 1 := (hΛ k).2.2
    rw [hdiag k, Matrix.trace_diagonal, ← Complex.ofReal_sum] at htr
    exact Complex.ofReal_injective (htr.trans Complex.ofReal_one.symm)
  refine ⟨A, lam, hcoeff, hbond,
    { right_canonical := hright
      left_transfer := fun m => by
        change ∑ i, (B.tensor m i)ᴴ * Matrix.diagonal (fun α => (lam m.castSucc α : ℂ)) *
            B.tensor m i = Matrix.diagonal (fun α => (lam m.succ α : ℂ))
        rw [← hdiag m.castSucc, ← hdiag m.succ]
        exact hleft m
      pos := hpos
      sum_eq_one := hsum }⟩

/-- **Completeness and canonical form of open-boundary MPS** (arXiv:quant-ph/0608197,
Theorem `thm:OBC-Vidal`, lines 431--443): every normalized state `ψ` on `N ≥ 1` sites has an
exact open-boundary canonical form of bond dimension at most `d^{⌊N/2⌋}` whose bond dimensions
equal the cut ranks. -/
theorem exists_isCanonicalForm_pow_half (hN : 0 < N) {ψ : (Fin N → Fin d) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ (A : OBCChainTensor d (d ^ (N / 2)) N)
      (lam : ∀ k : Fin (N + 1), Fin (A.bondDim k) → ℝ),
      A.coeff = ψ ∧ (∀ k, A.bondDim k = cutRank (interval N 0 k.val) ψ) ∧
        A.IsCanonicalForm lam := by
  let : NeZero d := ⟨by
    rintro rfl
    have h0 : ψ = 0 := funext fun σ => Fin.elim0 (σ ⟨0, hN⟩)
    simp [h0] at hψ⟩
  exact exists_isCanonicalForm_of_cutRank_le hN hψ fun k =>
    MPSPreparation.cutRank_le_pow_half ψ k.val

end Existence

section ReducedDensitySpectrum

variable {d D N : ℕ}

/-- The normalized left Schmidt frame `V_k = F_k Λ_k^{-1/2}` at cut `k`, obtained by rescaling
the columns of the physical prefix matrix by the inverse square roots of the bond weights
(arXiv:quant-ph/0608197, lines 444--456). -/
noncomputable def schmidtLeftMatrix (A : OBCChainTensor d D N)
    (lam : ∀ k : Fin (N + 1), Fin (A.bondDim k) → ℝ) (k : Fin (N + 1)) :
    Matrix (RegionConfig (fun _ : Fin N ↦ Fin d) (interval N 0 k.val)) (Fin (A.bondDim k)) ℂ :=
  A.physicalPrefixMatrix k * Matrix.diagonal (fun α => ((Real.sqrt (lam k α))⁻¹ : ℂ))

namespace IsCanonicalForm

variable {A : OBCChainTensor d D N} {lam : ∀ k : Fin (N + 1), Fin (A.bondDim k) → ℝ}

/-- In canonical form, the normalized left Schmidt frame `V_k` is a column isometry:
`V_k^† V_k = 1` (arXiv:quant-ph/0608197, lines 444--456). -/
theorem schmidtLeftMatrix_conjTranspose_mul_self (hA : A.IsCanonicalForm lam) (k : Fin (N + 1)) :
    (A.schmidtLeftMatrix lam k)ᴴ * A.schmidtLeftMatrix lam k = 1 := by
  set Sinv : Matrix (Fin (A.bondDim k)) (Fin (A.bondDim k)) ℂ :=
    Matrix.diagonal (fun α => ((Real.sqrt (lam k α))⁻¹ : ℂ)) with hSinv
  have hSinvH : Sinvᴴ = Sinv := by
    simp [hSinv, Matrix.diagonal_conjTranspose]
  calc
    (A.schmidtLeftMatrix lam k)ᴴ * A.schmidtLeftMatrix lam k
        = (A.physicalPrefixMatrix k * Sinv)ᴴ * (A.physicalPrefixMatrix k * Sinv) := rfl
    _ = Sinv * ((A.physicalPrefixMatrix k)ᴴ * A.physicalPrefixMatrix k) * Sinv := by
          simp only [Matrix.conjTranspose_mul, hSinvH, Matrix.mul_assoc]
    _ = Sinv * Matrix.diagonal (fun α => (lam k α : ℂ)) * Sinv := by
          rw [hA.physicalPrefixMatrix_gram k]
    _ = Matrix.diagonal (fun α =>
          (((Real.sqrt (lam k α))⁻¹ * lam k α *
            (Real.sqrt (lam k α))⁻¹ : ℝ) : ℂ)) := by
          simp only [hSinv, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul, Complex.ofReal_inv]
    _ = 1 := by
          have h1 : ∀ α : Fin (A.bondDim k),
              ((Real.sqrt (lam k α))⁻¹ * lam k α * (Real.sqrt (lam k α))⁻¹ : ℝ) = 1 := by
            intro α
            have hpos := hA.pos k α
            have hsq : Real.sqrt (lam k α) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
            field_simp [hsq]
            exact (Real.sq_sqrt hpos.le).symm
          simp [h1]

/-- The physical prefix matrix factors as `F_k = V_k Λ_k^{1/2}`
(arXiv:quant-ph/0608197, lines 444--456). -/
theorem physicalPrefixMatrix_eq_schmidtLeftMatrix_mul_sqrt (hA : A.IsCanonicalForm lam)
    (k : Fin (N + 1)) :
    A.physicalPrefixMatrix k =
      A.schmidtLeftMatrix lam k * Matrix.diagonal (fun α => (Real.sqrt (lam k α) : ℂ)) := by
  rw [schmidtLeftMatrix, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have h1 : (fun α : Fin (A.bondDim k) =>
      ((Real.sqrt (lam k α))⁻¹ : ℂ) * (Real.sqrt (lam k α) : ℂ)) = fun _ => 1 := by
    funext α
    have hsq : (Real.sqrt (lam k α) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hA.pos k α)).ne'
    exact inv_mul_cancel₀ hsq
  rw [h1, Matrix.diagonal_one, Matrix.mul_one]

/-- **Cut Schmidt decomposition from canonical form** (arXiv:quant-ph/0608197, lines 444--456):
at every cut `k`, the coefficient matrix factors as `M_k = V_k Λ_k^{1/2} G_k` with
`V_k^† V_k = 1` and `G_k G_k^† = 1`. -/
theorem cutMatrix_eq_schmidtDecomposition (hA : A.IsCanonicalForm lam) (k : Fin (N + 1)) :
    cutMatrix (interval N 0 k.val) A.coeff =
      A.schmidtLeftMatrix lam k * Matrix.diagonal (fun α => (Real.sqrt (lam k α) : ℂ)) *
        A.physicalSuffixMatrix k := by
  rw [A.cutMatrix_eq_physicalPrefix_mul_suffix k,
    hA.physicalPrefixMatrix_eq_schmidtLeftMatrix_mul_sqrt k]

/-- **Spectral form of the reduced density operator** (arXiv:quant-ph/0608197, lines 454--456):
at every cut `k`, the reduced density operator `ρ_k = Tr_{k,…,N-1} |ψ⟩⟨ψ|` satisfies
`ρ_k = V_k Λ_k V_k^†`, where `V_k = A.schmidtLeftMatrix lam k` is a column isometry. -/
theorem regionState_eq_schmidtLeftMatrix_mul_diagonal (hA : A.IsCanonicalForm lam)
    (k : Fin (N + 1)) :
    regionState (WithLp.toLp 2 A.coeff) (interval N 0 k.val) =
      A.schmidtLeftMatrix lam k * Matrix.diagonal (fun α => (lam k α : ℂ)) *
        (A.schmidtLeftMatrix lam k)ᴴ := by
  set S : Matrix (Fin (A.bondDim k)) (Fin (A.bondDim k)) ℂ :=
    Matrix.diagonal (fun α => (Real.sqrt (lam k α) : ℂ)) with hS
  have hSH : Sᴴ = S := by
    simp [hS, Matrix.diagonal_conjTranspose]
  have hSS : S * S = Matrix.diagonal (fun α => (lam k α : ℂ)) := by
    rw [hS, Matrix.diagonal_mul_diagonal]
    congr 1
    funext α
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.pos k α).le]
  calc
    regionState (WithLp.toLp 2 A.coeff) (interval N 0 k.val)
        = cutMatrix (interval N 0 k.val) A.coeff * (cutMatrix (interval N 0 k.val) A.coeff)ᴴ :=
          ManyBody.regionState_eq_cutMatrix_mul_conjTranspose (WithLp.toLp 2 A.coeff) _
    _ = A.physicalPrefixMatrix k *
          (A.physicalSuffixMatrix k * (A.physicalSuffixMatrix k)ᴴ) *
          (A.physicalPrefixMatrix k)ᴴ := by
          rw [A.cutMatrix_eq_physicalPrefix_mul_suffix k, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = A.physicalPrefixMatrix k * (A.physicalPrefixMatrix k)ᴴ := by
          rw [hA.physicalSuffixMatrix_coisometry k, Matrix.mul_one]
    _ = A.schmidtLeftMatrix lam k * (S * S) * (A.schmidtLeftMatrix lam k)ᴴ := by
          rw [hA.physicalPrefixMatrix_eq_schmidtLeftMatrix_mul_sqrt k, ← hS,
            Matrix.conjTranspose_mul, hSH]
          simp only [Matrix.mul_assoc]
    _ = A.schmidtLeftMatrix lam k * Matrix.diagonal (fun α => (lam k α : ℂ)) *
          (A.schmidtLeftMatrix lam k)ᴴ := by
          rw [hSS]

/-- **Nonzero spectrum of the reduced density operator** (arXiv:quant-ph/0608197, lines
454--456): at every cut `k`, the multiset of nonzero eigenvalues of the reduced density operator
`ρ_k = Tr_{k,…,N-1} |ψ⟩⟨ψ|` equals the multiset of diagonal entries of `Λ_k`. -/
theorem nonzero_eigenvalues_regionState_eq (hA : A.IsCanonicalForm lam) (k : Fin (N + 1)) :
    (Finset.univ.val.map
      (ManyBody.regionState_isHermitian (interval N 0 k.val)
        (WithLp.toLp 2 A.coeff)).eigenvalues).filter (· ≠ 0) =
      Finset.univ.val.map (lam k) := by
  classical
  set ρ := regionState (WithLp.toLp 2 A.coeff) (interval N 0 k.val)
  let hρ : ρ.IsHermitian := ManyBody.regionState_isHermitian _ _
  set F := A.physicalPrefixMatrix k with hFdef
  set Λ := Matrix.diagonal (fun α : Fin (A.bondDim k) => (lam k α : ℂ)) with hΛdef
  have hρ_eq : ρ = F * Fᴴ := by
    calc
      ρ = cutMatrix (interval N 0 k.val) A.coeff * (cutMatrix (interval N 0 k.val) A.coeff)ᴴ :=
            ManyBody.regionState_eq_cutMatrix_mul_conjTranspose (WithLp.toLp 2 A.coeff) _
      _ = F * (A.physicalSuffixMatrix k * (A.physicalSuffixMatrix k)ᴴ) * Fᴴ := by
            rw [A.cutMatrix_eq_physicalPrefix_mul_suffix k, ← hFdef, Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
      _ = F * Fᴴ := by rw [hA.physicalSuffixMatrix_coisometry k, Matrix.mul_one]
  have hΛ_eq : Fᴴ * F = Λ := hA.physicalPrefixMatrix_gram k
  have hcp :
      (Polynomial.X ^ Fintype.card (Fin (A.bondDim k)) * ρ.charpoly).roots =
        (Polynomial.X ^ Fintype.card
          (RegionConfig (fun _ : Fin N ↦ Fin d) (interval N 0 k.val)) * Λ.charpoly).roots := by
    rw [hρ_eq, ← hΛ_eq, Matrix.charpoly_mul_comm']
  rw [Polynomial.roots_mul
        (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero),
      Polynomial.roots_mul
        (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero),
      Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_X] at hcp
  have hfilt := congrArg (Multiset.filter (· ≠ (0 : ℂ))) hcp
  simp only [Multiset.filter_add, Multiset.filter_nsmul, Multiset.filter_singleton,
    ne_eq, not_true_eq_false, ↓reduceIte, Multiset.empty_eq_zero, smul_zero, zero_add] at hfilt
  have hρ_roots : ρ.charpoly.roots =
      (Finset.univ.val.map hρ.eigenvalues).map Complex.ofReal := by
    rw [hρ.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    rfl
  have hΛ_roots : Λ.charpoly.roots = (Finset.univ.val.map (lam k)).map Complex.ofReal := by
    rw [hΛdef, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map]
      rfl
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [hρ_roots, hΛ_roots] at hfilt
  have h1 : (Multiset.map Complex.ofReal (Finset.univ.val.map hρ.eigenvalues)).filter (· ≠ 0) =
      Multiset.map Complex.ofReal ((Finset.univ.val.map hρ.eigenvalues).filter (· ≠ 0)) := by
    rw [Multiset.filter_map]
    congr 1
    exact Multiset.filter_congr fun x _ => Complex.ofReal_ne_zero
  have h2 : (Multiset.map Complex.ofReal (Finset.univ.val.map (lam k))).filter (· ≠ 0) =
      Multiset.map Complex.ofReal (Finset.univ.val.map (lam k)) :=
    Multiset.filter_eq_self.mpr fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
      obtain ⟨α, _, rfl⟩ := Multiset.mem_map.mp hx
      exact Complex.ofReal_ne_zero.mpr (hA.pos k α).ne'
  rw [h1, h2] at hfilt
  exact Multiset.map_injective Complex.ofReal_injective hfilt

end IsCanonicalForm

end ReducedDensitySpectrum

section Uniqueness

variable {d D₁ D₂ N : ℕ}

namespace IsCanonicalForm

/-- **Uniqueness of the bond-weight spectrum** (arXiv:quant-ph/0608197, lines 453--456):
any two canonical forms of the same state have identical multisets of diagonal bond weights at
every cut. -/
theorem spectrum_multiset_eq_of_coeff_eq
    {A : OBCChainTensor d D₁ N} {B : OBCChainTensor d D₂ N}
    {lamA : ∀ k : Fin (N + 1), Fin (A.bondDim k) → ℝ}
    {lamB : ∀ k : Fin (N + 1), Fin (B.bondDim k) → ℝ}
    (hA : A.IsCanonicalForm lamA) (hB : B.IsCanonicalForm lamB) (hcoeff : A.coeff = B.coeff)
    (k : Fin (N + 1)) :
    Finset.univ.val.map (lamA k) = Finset.univ.val.map (lamB k) := by
  rw [← hA.nonzero_eigenvalues_regionState_eq k, ← hB.nonzero_eigenvalues_regionState_eq k,
    hcoeff]

/-- **Uniqueness of the open-boundary canonical form up to permutations and degeneracies in the
Schmidt decomposition** (arXiv:quant-ph/0608197, lines 453--454): any two canonical forms
`(A, lamA)` and `(B, lamB)` representing the same state have equal bond dimensions at every cut
and are related by unitary bond matrices `U_k` (with trivial scalar endpoints `U_0 = 1`,
`U_N = 1`) that conjugate `Λ_{A,k}` to `Λ_{B,k}`, vanish between distinct Schmidt weights
(`U_k α β ≠ 0 → lamA k α = lamB k β`), and satisfy `B_m^i = U_m^† A_m^i U_{m+1}`. -/
theorem exists_unitary_gauge_of_coeff_eq
    {A : OBCChainTensor d D₁ N} {B : OBCChainTensor d D₂ N}
    {lamA : ∀ k : Fin (N + 1), Fin (A.bondDim k) → ℝ}
    {lamB : ∀ k : Fin (N + 1), Fin (B.bondDim k) → ℝ}
    (hA : A.IsCanonicalForm lamA) (hB : B.IsCanonicalForm lamB) (hcoeff : A.coeff = B.coeff) :
    ∃ U : ∀ k : Fin (N + 1), Matrix (Fin (A.bondDim k)) (Fin (B.bondDim k)) ℂ,
      (∀ k, A.bondDim k = B.bondDim k) ∧
      (∀ k, U k * (U k)ᴴ = 1 ∧ (U k)ᴴ * U k = 1) ∧
      (∀ a b, U 0 a b = 1) ∧ (∀ a b, U (Fin.last N) a b = 1) ∧
      (∀ k, (U k)ᴴ * Matrix.diagonal (fun α => (lamA k α : ℂ)) * U k =
        Matrix.diagonal (fun β => (lamB k β : ℂ))) ∧
      (∀ k α β, U k α β ≠ 0 → lamA k α = lamB k β) ∧
      ∀ (p : Fin N) (i : Fin d), B.tensor p i = (U p.castSucc)ᴴ * A.tensor p i * U p.succ := by
  classical
  let U : ∀ k : Fin (N + 1), Matrix (Fin (A.bondDim k)) (Fin (B.bondDim k)) ℂ :=
    fun k => A.physicalSuffixMatrix k * (B.physicalSuffixMatrix k)ᴴ
  have hdim : ∀ k, A.bondDim k = B.bondDim k := fun k => by
    rw [hA.bondDim_eq_cutRank k, hB.bondDim_eq_cutRank k, hcoeff]
  have hFA_U : ∀ k, A.physicalPrefixMatrix k * U k = B.physicalPrefixMatrix k := fun k => by
    calc
      A.physicalPrefixMatrix k * (A.physicalSuffixMatrix k * (B.physicalSuffixMatrix k)ᴴ)
          = (A.physicalPrefixMatrix k * A.physicalSuffixMatrix k) *
              (B.physicalSuffixMatrix k)ᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = cutMatrix (interval N 0 k.val) A.coeff * (B.physicalSuffixMatrix k)ᴴ := by
            rw [A.cutMatrix_eq_physicalPrefix_mul_suffix k]
      _ = cutMatrix (interval N 0 k.val) B.coeff * (B.physicalSuffixMatrix k)ᴴ := by
            rw [hcoeff]
      _ = B.physicalPrefixMatrix k *
            (B.physicalSuffixMatrix k * (B.physicalSuffixMatrix k)ᴴ) := by
            rw [B.cutMatrix_eq_physicalPrefix_mul_suffix k, Matrix.mul_assoc]
      _ = B.physicalPrefixMatrix k := by
            rw [hB.physicalSuffixMatrix_coisometry k, Matrix.mul_one]
  have hFB_Uh : ∀ k, B.physicalPrefixMatrix k * (U k)ᴴ = A.physicalPrefixMatrix k := fun k => by
    have hUh : (U k)ᴴ = B.physicalSuffixMatrix k * (A.physicalSuffixMatrix k)ᴴ := by
      simp [U, Matrix.conjTranspose_mul]
    calc
      B.physicalPrefixMatrix k * (U k)ᴴ
          = (B.physicalPrefixMatrix k * B.physicalSuffixMatrix k) *
              (A.physicalSuffixMatrix k)ᴴ := by rw [hUh, Matrix.mul_assoc]
      _ = cutMatrix (interval N 0 k.val) A.coeff * (A.physicalSuffixMatrix k)ᴴ := by
            rw [← B.cutMatrix_eq_physicalPrefix_mul_suffix k, hcoeff]
      _ = A.physicalPrefixMatrix k *
            (A.physicalSuffixMatrix k * (A.physicalSuffixMatrix k)ᴴ) := by
            rw [A.cutMatrix_eq_physicalPrefix_mul_suffix k, Matrix.mul_assoc]
      _ = A.physicalPrefixMatrix k := by
            rw [hA.physicalSuffixMatrix_coisometry k, Matrix.mul_one]
  have hunit : ∀ k, U k * (U k)ᴴ = 1 ∧ (U k)ᴴ * U k = 1 := fun k => by
    constructor
    · apply (hA.posDef k).isUnit.mul_left_cancel
      calc
        Matrix.diagonal (fun α => (lamA k α : ℂ)) * (U k * (U k)ᴴ)
            = (A.physicalPrefixMatrix k)ᴴ * ((A.physicalPrefixMatrix k * U k) * (U k)ᴴ) := by
              rw [← hA.physicalPrefixMatrix_gram k]
              simp only [Matrix.mul_assoc]
        _ = (A.physicalPrefixMatrix k)ᴴ * A.physicalPrefixMatrix k := by
              rw [hFA_U k, hFB_Uh k]
        _ = Matrix.diagonal (fun α => (lamA k α : ℂ)) * 1 := by
              rw [hA.physicalPrefixMatrix_gram k, Matrix.mul_one]
    · apply (hB.posDef k).isUnit.mul_left_cancel
      calc
        Matrix.diagonal (fun β => (lamB k β : ℂ)) * ((U k)ᴴ * U k)
            = (B.physicalPrefixMatrix k)ᴴ * ((B.physicalPrefixMatrix k * (U k)ᴴ) * U k) := by
              rw [← hB.physicalPrefixMatrix_gram k]
              simp only [Matrix.mul_assoc]
        _ = (B.physicalPrefixMatrix k)ᴴ * B.physicalPrefixMatrix k := by
              rw [hFB_Uh k, hFA_U k]
        _ = Matrix.diagonal (fun β => (lamB k β : ℂ)) * 1 := by
              rw [hB.physicalPrefixMatrix_gram k, Matrix.mul_one]
  have hdiag : ∀ k, (U k)ᴴ * Matrix.diagonal (fun α => (lamA k α : ℂ)) * U k =
      Matrix.diagonal (fun β => (lamB k β : ℂ)) := fun k => by
    calc
      (U k)ᴴ * Matrix.diagonal (fun α => (lamA k α : ℂ)) * U k
          = (U k)ᴴ * ((A.physicalPrefixMatrix k)ᴴ * A.physicalPrefixMatrix k) * U k := by
            rw [hA.physicalPrefixMatrix_gram k]
      _ = (A.physicalPrefixMatrix k * U k)ᴴ * (A.physicalPrefixMatrix k * U k) := by
            conv_rhs => rw [Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun β => (lamB k β : ℂ)) := by
            rw [hFA_U k, hB.physicalPrefixMatrix_gram k]
  have hblock : ∀ k α β, U k α β ≠ 0 → lamA k α = lamB k β := fun k α β hne => by
    have hinter : Matrix.diagonal (fun a => (lamA k a : ℂ)) * U k =
        U k * Matrix.diagonal (fun b => (lamB k b : ℂ)) := by
      calc
        Matrix.diagonal (fun a => (lamA k a : ℂ)) * U k
            = (U k * (U k)ᴴ) * Matrix.diagonal (fun a => (lamA k a : ℂ)) * U k := by
              rw [(hunit k).1, Matrix.one_mul]
        _ = U k * ((U k)ᴴ * Matrix.diagonal (fun a => (lamA k a : ℂ)) * U k) := by
              simp only [Matrix.mul_assoc]
        _ = U k * Matrix.diagonal (fun b => (lamB k b : ℂ)) := by rw [hdiag k]
    have hent := congrFun (congrFun hinter α) β
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hent
    have hsub : ((lamA k α : ℂ) - (lamB k β : ℂ)) * U k α β = 0 := by
      linear_combination hent
    have heq : (lamA k α : ℂ) = (lamB k β : ℂ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hne)
    exact Complex.ofReal_injective heq
  have hU0 : ∀ a b, U 0 a b = 1 := fun a b => by
    let u₀ : RegionConfig (fun _ : Fin N ↦ Fin d) (interval N 0 (0 : Fin (N + 1)).val) :=
      fun s => False.elim (Nat.not_lt_zero _ (ManyBody.mem_interval_zero_iff.mp s.property))
    let : Unique (Fin (A.bondDim 0)) := Equiv.unique (finCongr A.left_dim)
    have h0 := congrFun (congrFun (hFA_U 0) u₀) b
    rw [Matrix.mul_apply, Fintype.sum_unique, Subsingleton.elim default a,
      A.physicalPrefixMatrix_zero u₀ a, B.physicalPrefixMatrix_zero u₀ b, one_mul] at h0
    exact h0
  have hUN : ∀ a b, U (Fin.last N) a b = 1 := fun a b => by
    let : IsEmpty {s : Fin N // s ∉ interval N 0 (Fin.last N).val} := ⟨fun s => by
      have := s.val.isLt
      have := ManyBody.notMem_interval_zero_iff.mp s.property
      simp only [Fin.val_last] at this
      omega⟩
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_unique,
      OBCChainTensor.physicalSuffixMatrix_last, star_one, mul_one]
  have hsite : ∀ (p : Fin N) (i : Fin d),
      B.tensor p i = (U p.castSucc)ᴴ * A.tensor p i * U p.succ := fun p i => by
    have hF : A.physicalPrefixMatrix p.castSucc * (A.tensor p i * U p.succ) =
        A.physicalPrefixMatrix p.castSucc * (U p.castSucc * B.tensor p i) := by
      ext u q
      calc
        (A.physicalPrefixMatrix p.castSucc * (A.tensor p i * U p.succ)) u q
            = ∑ c, (A.physicalPrefixMatrix p.castSucc * A.tensor p i) u c * U p.succ c q := by
              rw [← Matrix.mul_assoc, Matrix.mul_apply]
        _ = ∑ c, A.physicalPrefixMatrix p.succ (MPSPreparation.extendCutPrefix p.val u i) c *
              U p.succ c q := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [A.physicalPrefixMatrix_step p u i c]
        _ = (A.physicalPrefixMatrix p.succ * U p.succ)
              (MPSPreparation.extendCutPrefix p.val u i) q := rfl
        _ = B.physicalPrefixMatrix p.succ (MPSPreparation.extendCutPrefix p.val u i) q := by
              rw [hFA_U p.succ]
        _ = (B.physicalPrefixMatrix p.castSucc * B.tensor p i) u q :=
              B.physicalPrefixMatrix_step p u i q
        _ = (A.physicalPrefixMatrix p.castSucc * (U p.castSucc * B.tensor p i)) u q := by
              rw [← hFA_U p.castSucc, Matrix.mul_assoc]
    have hAU : A.tensor p i * U p.succ = U p.castSucc * B.tensor p i := by
      have hΛeq : Matrix.diagonal (fun α => (lamA p.castSucc α : ℂ)) *
            (A.tensor p i * U p.succ) =
          Matrix.diagonal (fun α => (lamA p.castSucc α : ℂ)) *
            (U p.castSucc * B.tensor p i) := by
        rw [← hA.physicalPrefixMatrix_gram p.castSucc, Matrix.mul_assoc, Matrix.mul_assoc, hF]
      ext α β
      have hent := congrFun (congrFun hΛeq α) β
      simp only [Matrix.diagonal_mul] at hent
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hA.pos p.castSucc α).ne') hent
    calc
      B.tensor p i = ((U p.castSucc)ᴴ * U p.castSucc) * B.tensor p i := by
            rw [(hunit p.castSucc).2, Matrix.one_mul]
      _ = (U p.castSucc)ᴴ * (U p.castSucc * B.tensor p i) := Matrix.mul_assoc _ _ _
      _ = (U p.castSucc)ᴴ * (A.tensor p i * U p.succ) := by rw [← hAU]
      _ = (U p.castSucc)ᴴ * A.tensor p i * U p.succ := (Matrix.mul_assoc _ _ _).symm
  exact ⟨U, hdim, hunit, hU0, hUN, hdiag, hblock, hsite⟩

end IsCanonicalForm

end Uniqueness

end OBCChainTensor

namespace MPSPreparation

variable {d D N : ℕ}

/-- **Canonical open-boundary representations from cut ranks** (arXiv:quant-ph/0608197,
Theorem `thm:OBC-Vidal` and lines 456--458): on a chain of positive length, a state admits an
open-boundary canonical form with common bond bound `D` if and only if it is normalized and all
its cut ranks are at most `D`. -/
theorem exists_isCanonicalForm_iff_cutRank_le (hN : 0 < N) {ψ : (Fin N → Fin d) → ℂ} :
    (∃ (A : OBCChainTensor d D N) (lam : ∀ k : Fin (N + 1), Fin (A.bondDim k) → ℝ),
      A.coeff = ψ ∧ A.IsCanonicalForm lam) ↔
      star ψ ⬝ᵥ ψ = 1 ∧ ∀ k : Fin (N + 1), cutRank (interval N 0 k.val) ψ ≤ D := by
  constructor
  · rintro ⟨A, lam, rfl, hA⟩
    exact ⟨hA.star_coeff_dotProduct_self,
      fun k => (A.cutRank_coeff_le k).trans (A.bondDim_le k)⟩
  · rintro ⟨hψ, hD⟩
    obtain ⟨A, lam, hcoeff, -, hA⟩ :=
      OBCChainTensor.exists_isCanonicalForm_of_cutRank_le hN hψ hD
    exact ⟨A, lam, hcoeff, hA⟩

end MPSPreparation
