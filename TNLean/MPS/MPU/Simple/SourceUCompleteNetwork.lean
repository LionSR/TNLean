/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.SimpleMPU.DoubleLayerContraction
public import TNLean.MPS.Operator.Unitary.SourceUV
import TNLean.MPS.MPU.Simple.MatchingContractions
import TNLean.MPS.MPU.Simple.SourceVIsometry
import QICLean.Algebra.Combinatorics.FinSumPermutation
import TNLean.Tactic.MatrixReciprocalSmul

/-!
# The complete network for the paper source gate u

This file follows the contraction in CPSV17 Lemma `lemuisometry`.  The source
gate is the staggered contraction \(u=Y_2\mathbin{-}Y_1\).  Its Gram matrix is
first expanded into the literal reflected--direct four-tensor network in
Figure `II_uUnitary.png`.  The network is then closed against a fixed pair
\(E^K=|\rho)(\Phi|\), while the two retained one-site letters remain outside
the \(K\)-site interior.  The normalized input tail gives \(u^\dagger u=\Id\)
and \(d^2\le r\ell\).

The closing theorems in the `SourceFactors` namespace are generic: they take
arbitrary supplied source factors for an arbitrary positive weight together
with the stabilized fixed pair \(E^K=|\rho)(\Phi|\), and assume nothing else
about \(\mathcal U\).  Lemma `lemuisometry` itself is stated for an MPU in
canonical form II, where the diagonal positive weight and the stabilized power
are both recorded by the convention.  In that convention, \(\rho\) is diagonal
with positive weights; see `Papers/1703.09188/paper_v2.tex` at lines 269--280
and line 495.  Diagonality is load-bearing in the coordinate proof: column
stacking makes the Gram closure insert \(|\rho^{\mathsf T})(\Phi|\), while
stabilization supplies \(|\rho)(\Phi|\), and the two agree because
\(\rho^{\mathsf T}=\rho\).  The generic theorems keep `SourceFactors U ρ` built
from the printed weight, expose the convention as `ρ.IsDiag`, and use only
`ρ.IsSymm` for the algebraic trace closure.  The column-stacking orientation is
recorded in `docs/paper-gaps/mpu_source_cut_orientation.tex`.

Source: arXiv:1703.09188, equations `Erightleft`, `X1X2b`, `uu`, and
`uUnitary`, and Lemma `lemuisometry` (lines 269--280 and 487--557).

## Transfer-power adapter for the paper source gate u

This module converts a supplied normalized transfer-matrix power at length
\(J\) into the direct double-layer fixed pair at length \(JD^2\), then applies
the arbitrary-interior complete-network theorem for the paper gate
\(u=Y_2\mathbin{-}Y_1\).

The theorem below is the reusable generic step: it takes supplied source
factors for an arbitrary positive weight, together with the raw rank-one
transfer identity and the source's diagonal coordinates, and assumes nothing
else about the tensor.  Lemma `lemuisometry` itself is stated for an MPU in
canonical form II, where both are recorded by the convention.  The step keeps
`SourceFactors U ρ`; no source factor is recomputed from
\(\rho^{\mathsf T}\).  The column-stacking orientation is documented in
`docs/paper-gaps/mpu_source_cut_orientation.tex`.

Source: arXiv:1703.09188, equations `Erightleft`, `X1X2b`, and `uUnitary`,
and Lemma `lemuisometry` (lines 269--280 and 487--557).
-/

@[expose] public section

section

open scoped Matrix BigOperators ComplexOrder Kronecker
open Matrix

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} (U : MPTensor (α × α) (Fin D))

namespace SourceFactors

/-- The paper gate \(u=Y_2\mathbin{-}Y_1\) is the diagonal virtual
contraction of `sourceYTensor`, with the physical and source-bond orders
displayed explicitly.

Source: CPSV17 equation `uu` and Figure `II_umatrix.png` (lines 532--543). -/
private theorem sourceU_eq_diagonal_sourceYTensor
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    (l : Fin ℓ[U]) (r : Fin r[U]) (i₁ i₂ : α) :
    sourceU U S (l, r) (i₁, i₂) =
      ∑ β : Fin D, sourceYTensor U S (r, l) ((β, i₂), (i₁, β)) := by
  apply Finset.sum_congr rfl
  intro β _
  simp only [sourceYTensor_apply]
  ring

/-- The Gram matrix of the paper gate \(u=Y_2\mathbin{-}Y_1\) is
the literal staggered reflected--direct four-\(\mathcal U\) network.  The pair
`p` is starred and `q` is unstarred.

The first retained physical coordinate belongs to the direct input layer;
the second belongs to the reflected output layer.  No mixed \(Y_1\)--\(X_2\)
kernel or ambient source-factor coisometry is used.

Source: CPSV17 equation `uUnitary` and Lemma `lemuisometry` (lines 545--557).
-/
theorem sourceU_gram_eq_staggered_four_u
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    (p q : α × α) :
    (∑ lr, sourceU U S lr q * star (sourceU U S lr p)) =
      ∑ a : Fin D, ∑ a' : Fin D, ∑ β : Fin D, ∑ β' : Fin D,
      ∑ γ : Fin D, ∑ j₁ : α, ∑ j₂ : α,
        star (U (j₁, p.2) a β) * ρ β β' * U (j₁, q.2) a' β' *
          (star (U (j₂, p.1) γ a) * U (j₂, q.1) γ a') := by
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  rw [Fintype.sum_prod_type]
  simp_rw [sourceU_eq_diagonal_sourceYTensor, star_sum]
  simp_rw [Finset.sum_mul_sum]
  let f := fun (l : Fin ℓ[U]) (r : Fin r[U]) (a' a : Fin D) ↦
    sourceYTensor U S (r, l) ((a', q₂), (q₁, a')) *
      star (sourceYTensor U S (r, l) ((a, p₂), (p₁, a)))
  change (∑ l, ∑ r, ∑ a', ∑ a, f l r a' a) = _
  calc
    _ = ∑ a, ∑ a', ∑ l, ∑ r,
        star (sourceYTensor U S (r, l) ((a, p₂), (p₁, a))) *
          sourceYTensor U S (r, l) ((a', q₂), (q₁, a')) := by
      rw [Fintype.sum_last_first_four]
      refine Finset.sum_congr₂ fun a _ a' _ ↦ ?_
      refine Finset.sum_congr₂ fun l _ r _ ↦ ?_
      simp only [f]
      ring
    _ = ∑ a, ∑ a', ∑ r, ∑ l,
        star (sourceYTensor U S (r, l) ((a, p₂), (p₁, a))) *
          sourceYTensor U S (r, l) ((a', q₂), (q₁, a')) := by
      refine Finset.sum_congr₂ fun a _ a' _ ↦ ?_
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ a', ∑ β, ∑ β', ∑ γ, ∑ j₁, ∑ j₂,
        star (U (j₁, p₂) a β) * ρ β β' * U (j₁, q₂) a' β' *
          (star (U (j₂, p₁) γ a) * U (j₂, q₁) γ a') := by
      refine Finset.sum_congr₂ fun a _ a' _ ↦ ?_
      rw [← sourceYTensor_gram_eq_four_u_weighted U S
        (p₂, p₁) (q₂, q₁) (a, a) (a', a'),
        Fintype.sum_prod_type]
    _ = _ := rfl

/-- The Gram matrix of the paper gate \(u=Y_2\mathbin{-}Y_1\) closes to a
fixed-pair trace of two double-layer letters.  The source weight enters as
\(\rho^{\mathsf T}\) because `Matrix.vec` uses the column-stacking coordinates
fixed by `finProdFinEquiv`.  The pair `p` is starred and `q` is unstarred.

Source: CPSV17 equation `uUnitary` and Lemma `lemuisometry` (lines 545--557).
-/
theorem sourceU_gram_eq_transpose_fixed_pair_trace
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    (p q : α × α) :
    (∑ lr, sourceU U S lr q * star (sourceU U S lr p)) =
      Matrix.trace
        (doubleLayerTensor U (p.2, q.2) *
          Matrix.vecMulVec
            (fun x ↦ ρ.transpose.vec (finProdFinEquiv.symm x))
            (fun x ↦ (1 : Matrix (Fin D) (Fin D) ℂ).vec
              (finProdFinEquiv.symm x)) *
          doubleLayerTensor U (p.1, q.1)) := by
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  have hentry (a b : Fin D) :
      (doubleLayerTensor U (p₂, q₂) *
          Matrix.vecMulVec
            (fun x ↦ ρ.transpose.vec (finProdFinEquiv.symm x))
            (fun x ↦ (1 : Matrix (Fin D) (Fin D) ℂ).vec
              (finProdFinEquiv.symm x)) *
          doubleLayerTensor U (p₁, q₁))
          (finProdFinEquiv (a, b)) (finProdFinEquiv (a, b)) =
        ∑ β : Fin D, ∑ β' : Fin D, ∑ γ : Fin D,
        ∑ j₁ : α, ∑ j₂ : α,
          star (U (j₁, p₂) a β) * U (j₁, q₂) b β' * ρ β β' *
            (star (U (j₂, p₁) γ a) * U (j₂, q₁) γ b) := by
    simpa only [Matrix.transpose_apply] using
      doubleLayerTensor_rankOne_mul_apply_four_u U ρ.transpose
        (p₂, p₁) (q₂, q₁) (a, a) (b, b)
  have htrace :
      Matrix.trace
          (doubleLayerTensor U (p₂, q₂) *
            Matrix.vecMulVec
              (fun x ↦ ρ.transpose.vec (finProdFinEquiv.symm x))
              (fun x ↦ (1 : Matrix (Fin D) (Fin D) ℂ).vec
                (finProdFinEquiv.symm x)) *
            doubleLayerTensor U (p₁, q₁)) =
        ∑ a : Fin D, ∑ b : Fin D, ∑ β : Fin D, ∑ β' : Fin D,
        ∑ γ : Fin D, ∑ j₁ : α, ∑ j₂ : α,
          star (U (j₁, p₂) a β) * U (j₁, q₂) b β' * ρ β β' *
            (star (U (j₂, p₁) γ a) * U (j₂, q₁) γ b) := by
    unfold Matrix.trace
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr₂ fun a _ b _ ↦ ?_
    exact hentry a b
  rw [sourceU_gram_eq_staggered_four_u, htrace]
  refine Finset.sum_congr₂ fun a _ b _ ↦ ?_
  refine Finset.sum_congr₂ fun β _ β' _ ↦ ?_
  refine Finset.sum_congr₂ fun γ _ j₁ _ ↦ ?_
  apply Finset.sum_congr rfl
  intro j₂ _
  ring

end SourceFactors

/-- The normalized input-tail contraction is the closed direct double-layer
network with two retained input letters followed by the (K)-site interior.
The retained pair `p` is starred and `q` is unstarred.

Source: CPSV17 equation `uUnitary` and Lemma `lemuisometry` (lines 545--557).
-/
theorem normalized_mpo_input_tail_eq_closed_doubleLayer_trace
    (U : MPTensor (α × α) (Fin D)) (K : ℕ) (p q : α × α) :
    ((Fintype.card α : ℂ)⁻¹) ^ K *
        ∑ τ : Fin K → α, ∑ η : Fin (K + 2) → α,
          star (mpo U (K + 2) η
            ((finAddTwoArrowEquiv α K).symm (p, τ))) *
          mpo U (K + 2) η
            ((finAddTwoArrowEquiv α K).symm (q, τ)) =
      Matrix.trace
        (doubleLayerTensor U (p.1, q.1) * doubleLayerTensor U (p.2, q.2) *
          normalizedDiagonal (doubleLayerTensor U) ^ K) := by
  let W := doubleLayerTensor U
  have hη (σ τ : Fin (K + 2) → α) :
      (∑ η : Fin (K + 2) → α,
        star (mpo U (K + 2) η σ) * mpo U (K + 2) η τ) =
        mpo W (K + 2) σ τ := by
    have h := congrArg (fun M ↦ M σ τ) (mpo_doubleLayerTensor U (K + 2))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
    exact h.symm
  simp_rw [hη]
  have hword (τ : Fin K → α) :
      mpo W (K + 2) ((finAddTwoArrowEquiv α K).symm (p, τ))
          ((finAddTwoArrowEquiv α K).symm (q, τ)) =
        Matrix.trace (W (p.1, q.1) * W (p.2, q.2) *
          evalWord W (List.ofFn τ) (List.ofFn τ)) := by
    rw [mpo_apply, mpoMatrixEntry]
    simp only [finAddTwoArrowEquiv_symm_apply, List.ofFn_succ, evalWord_cons,
      Fin.cons_zero, Fin.cons_succ]
    rw [← Matrix.mul_assoc]
  simp_rw [hword]
  change ((Fintype.card α : ℂ)⁻¹) ^ K *
      ∑ τ : Fin K → α,
        Matrix.trace (W (p.1, q.1) * W (p.2, q.2) *
          evalWord W (List.ofFn τ) (List.ofFn τ)) =
    Matrix.trace (W (p.1, q.1) * W (p.2, q.2) * normalizedDiagonal W ^ K)
  rw [normalizedDiagonal_pow_eq_sum_evalWord W K]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_sum, Matrix.trace_sum]

namespace SourceFactors

/-- For a symmetric supplied source weight, the source-$u$ Gram matrix is the
closed direct double-layer trace for any matching fixed pair.  The source
factors remain those constructed from `ρ`; the pair `p` is starred and `q` is
unstarred.

Source: CPSV17 equation `uUnitary` and Lemma `lemuisometry` (lines 545--557),
with the fixed point in the diagonal coordinates of lines 269--280. -/
theorem sourceU_gram_eq_closed_doubleLayer_trace_of_isSymm
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ) (hρ : ρ.IsSymm) (K : ℕ)
    (hK : normalizedDiagonal (doubleLayerTensor U) ^ K =
      Matrix.vecMulVec (fun x ↦ ρ.vec (finProdFinEquiv.symm x))
        (fun x ↦ (1 : Matrix (Fin D) (Fin D) ℂ).vec (finProdFinEquiv.symm x)))
    (p q : α × α) :
    (∑ lr, sourceU U S lr q * star (sourceU U S lr p)) =
      Matrix.trace
        (doubleLayerTensor U (p.1, q.1) * doubleLayerTensor U (p.2, q.2) *
          normalizedDiagonal (doubleLayerTensor U) ^ K) := by
  rw [sourceU_gram_eq_transpose_fixed_pair_trace, hρ.eq, ← hK]
  exact Matrix.trace_mul_cycle _ _ _

/-- For the source's diagonal fixed point satisfying \(E^K=|\rho)(\Phi|\), the
source-$u$ Gram matrix is the normalized input-first contraction with one
length-$K$ interior and two retained one-site endpoints.  The pair `p` is
starred and `q` is unstarred.

Source: CPSV17 equation `uUnitary` and Lemma `lemuisometry` (lines 545--557),
with the fixed point in the diagonal coordinates of lines 269--280. -/
theorem sourceU_gram_eq_normalized_input_tail
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ) (hρdiag : ρ.IsDiag)
    (K : ℕ)
    (hK : normalizedDiagonal (doubleLayerTensor U) ^ K =
      Matrix.vecMulVec (fun x ↦ ρ.vec (finProdFinEquiv.symm x))
        (fun x ↦ (1 : Matrix (Fin D) (Fin D) ℂ).vec (finProdFinEquiv.symm x)))
    (p q : α × α) :
    (∑ lr, sourceU U S lr q * star (sourceU U S lr p)) =
      ((Fintype.card α : ℂ)⁻¹) ^ K *
        ∑ τ : Fin K → α, ∑ η : Fin (K + 2) → α,
          star (mpo U (K + 2) η
            ((finAddTwoArrowEquiv α K).symm (p, τ))) *
          mpo U (K + 2) η
            ((finAddTwoArrowEquiv α K).symm (q, τ)) := by
  rw [normalized_mpo_input_tail_eq_closed_doubleLayer_trace]
  exact sourceU_gram_eq_closed_doubleLayer_trace_of_isSymm U S hρdiag.isSymm K hK p q

/-- For supplied source factors and a diagonal fixed pair, the paper gate
\(u=Y_2\mathbin{-}Y_1\) of an MPU tensor is an isometry.

Source: CPSV17 Lemma `lemuisometry` (lines 545--557), with the fixed point in
the diagonal coordinates of lines 269--280. -/
theorem sourceU_isIsometry_of_isMPU [Nonempty α] (hU : IsMPU U)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ) (hρdiag : ρ.IsDiag)
    (K : ℕ)
    (hK : normalizedDiagonal (doubleLayerTensor U) ^ K =
      Matrix.vecMulVec (fun x ↦ ρ.vec (finProdFinEquiv.symm x))
        (fun x ↦ (1 : Matrix (Fin D) (Fin D) ℂ).vec (finProdFinEquiv.symm x))) :
    (sourceU U S).IsIsometry := by
  change (sourceU U S)ᴴ * sourceU U S = 1
  ext p q
  have h := sourceU_gram_eq_normalized_input_tail U S hρdiag K hK p q
  rw [hU.normalized_mpo_tail_isometry] at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← h]
  exact Finset.sum_congr rfl fun lr _ ↦ by
    rw [Matrix.conjTranspose_apply, mul_comm]

/-- The rank consequence of the supplied-fixed-pair source-$u$ isometry:
\(|\alpha|^2\le r\ell\).

Source: CPSV17 Lemma `lemuisometry` (lines 545--557). -/
theorem mul_self_le_rightRank_mul_leftRank_of_isMPU [Nonempty α] (hU : IsMPU U)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ) (hρdiag : ρ.IsDiag)
    (K : ℕ)
    (hK : normalizedDiagonal (doubleLayerTensor U) ^ K =
      Matrix.vecMulVec (fun x ↦ ρ.vec (finProdFinEquiv.symm x))
        (fun x ↦ (1 : Matrix (Fin D) (Fin D) ℂ).vec (finProdFinEquiv.symm x))) :
    Fintype.card α * Fintype.card α ≤ r[U] * ℓ[U] := by
  have h := Matrix.IsIsometry.card_le _ (sourceU_isIsometry_of_isMPU U hU S hρdiag K hK)
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm ℓ[U]] using h

end SourceFactors

variable {U} in
/-- Lemma `lemuisometry` under the source's standing convention: the compact-SVD
paper gate $u=Y_2\mathbin{-}Y_1$ of an MPU in canonical form II is an isometry.

The diagonal positive ambient fixed point, the stabilized rank-one power, and
the nonzero physical dimension are recorded by the convention, so none of them
is supplied as a separate hypothesis.

Source: CPSV17 Lemma `lemuisometry` (lines 545--557), with the fixed point in
the diagonal coordinates of `Erightleft` (lines 269--280). -/
theorem IsMPUCanonicalFormII.sourceU_isIsometry
    (hU : IsMPUCanonicalFormII U) :
    (sourceU U hU.ρ hU.ρ_posDef).IsIsometry :=
  have := hU.nonempty_phys
  SourceFactors.sourceU_isIsometry_of_isMPU U hU.isMPU
    (sourceFactors U hU.ρ hU.ρ_posDef) hU.ρ_isDiag _
    hU.normalizedDiagonal_pow_eq_vecMulVec

variable {U} in
/-- The rank consequence of Lemma `lemuisometry` under the standing
canonical-form-II convention: $|\alpha|^2\le r\ell$.

Source: CPSV17 Lemma `lemuisometry` (lines 545--557). -/
theorem IsMPUCanonicalFormII.mul_self_le_rightRank_mul_leftRank
    (hU : IsMPUCanonicalFormII U) :
    Fintype.card α * Fintype.card α ≤ r[U] * ℓ[U] := by
  have h := Matrix.IsIsometry.card_le _ hU.sourceU_isIsometry
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm ℓ[U]] using h

end MPOTensor

end

section

open scoped Matrix BigOperators ComplexOrder
open Matrix

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} (U : MPTensor (α × α) (Fin D))

namespace SourceFactors

/-- A trace-one transfer fixed pair at exponent \(J\) gives the normalized
source-$u$ input-tail identity with one length-\(JD^2\) interior and two
retained one-site endpoints.

Source: CPSV17 equation `uUnitary` and Lemma `lemuisometry` (lines 545--557),
with the fixed point in the diagonal coordinates of lines 269--280. -/
theorem sourceU_gram_eq_normalized_mpo_input_tail_of_isDiag
    [Nonempty α] [NeZero D]
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    (hρdiag : ρ.IsDiag) (hρtrace : Matrix.trace ρ = 1)
    (J : ℕ)
    (hpower :
      transferMatrix (Kraus.mapLM (normalizedFlattening U)) ^ J =
        Matrix.vecMulVec ρ.vec
          (1 : Matrix (Fin D) (Fin D) ℂ).vec)
    (p q : α × α) :
    let K := J * (D * D)
    (∑ lr, sourceU U S lr q * star (sourceU U S lr p)) =
      ((Fintype.card α : ℂ)⁻¹) ^ K *
        ∑ τ : Fin K → α, ∑ η : Fin (K + 2) → α,
          star (mpo U (K + 2) η
            ((finAddTwoArrowEquiv α K).symm (p, τ))) *
          mpo U (K + 2) η
            ((finAddTwoArrowEquiv α K).symm (q, τ)) := by
  dsimp only
  let K := J * (D * D)
  let ρ' : Fin (D * D) → ℂ :=
    fun x ↦ ρ.vec (finProdFinEquiv.symm x)
  let Φ' : Fin (D * D) → ℂ :=
    fun x ↦ (1 : Matrix (Fin D) (Fin D) ℂ).vec
      (finProdFinEquiv.symm x)
  have hfixed := normalizedDiagonal_blockOp_mul_sq_eq_vecMulVec_of_transfer_power
    U ρ hρtrace J hpower
  have hK : normalizedDiagonal (doubleLayerTensor U) ^ K =
      Matrix.vecMulVec ρ' Φ' := by
    dsimp only [K, ρ', Φ'] at hfixed ⊢
    rw [doubleLayerTensor_blockOp, normalizedDiagonal_blockOp] at hfixed
    exact hfixed
  exact sourceU_gram_eq_normalized_input_tail U S hρdiag K hK p q

end SourceFactors

end MPOTensor

end
