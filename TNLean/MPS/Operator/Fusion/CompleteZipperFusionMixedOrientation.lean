/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Fusion.CompleteZipperFusionPentagon
import QICLean.Algebra.Combinatorics.FinSumPermutation

/-!
# Mixed orientation of the actual fourfold fusion comparison

The proved forward pentagon has the form `C * B * A = E * D`. Cancelling
its first edge on the right gives `E * D * A⁻¹ = C * B`. In the triangular
operator/state embedding, the four remaining forward edges are the actual
L matrices, while the inverse first edge is GLM23's analysis-oriented F.

Both identities below follow from the constructed complete-zipper matrices.
No pentagon equation is a premise. Identifying their typed entries with the
source fusion/action maps is a separate algebraic step.

**Local fix (multiplicity indices):** GLM23's coupled pentagon must use the
F entry with upper `(d,η,χ)` and lower `(f,μ,ν)`; the printed source reverses
both pairs. See `docs/paper-gaps/glm23_multiplicity_l_indices.tex`.

## References

* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, `coupledpent`,
  lines 554--562.
* arXiv:1511.08090, `Fmove` and `pentagoneq`, lines 248--299.

## Indexed mixed pentagon for complete zipper fusion data

The mixed fourfold matrix identity has two forward comparisons followed by
one inverse comparison on its left-hand side. Evaluating its entries gives
the finite sums below, with every spectator multiplicity eliminated.

For an operator/operator/operator/state quadruple in the triangular fusion
family, the four forward coefficients become the actual action L matrices.
The remaining inverse coefficient has the analysis orientation of GLM23's
F symbol. The present theorem is stated for the constructed matrices of an
arbitrary complete zipper fusion family; no coherence equation is assumed.

The inverse entry has the left-tree pair `(mu, nu)` as its row and the
right-tree pair `(sigma, lambda)` as its column.

### References

* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, `coupledpent`,
  lines 554--562.
* arXiv:1511.08090, `Fmove` and `pentagoneq`, lines 248--299.
-/

@[expose] public section

section

open scoped Matrix Kronecker

namespace MPOTensor.CompleteZipperFusionFamily

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

universe u v

variable {Λ : Type u} [Fintype Λ] [DecidableEq Λ]
  {α : Type v} [Fintype α] [DecidableEq α]
  (Fus : CompleteZipperFusionFamily Λ α)

/-- The first lifted forward comparison followed by its inverse is the
identity on the left-inner fourfold multiplicity space. This is the inverse
direction needed to turn the ordinary pentagon into GLM23's mixed one. -/
theorem leftAssocToLeftInner_mul_leftInnerToLeftAssocInverse (a b c d e : Λ) :
    Fus.leftAssocToLeftInnerPrintedFMatrix a b c d e *
      Fus.leftInnerToLeftAssocInversePrintedFMatrix a b c d e = 1 := by
  unfold leftAssocToLeftInnerPrintedFMatrix leftInnerToLeftAssocInversePrintedFMatrix
  rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal'_mul]
  simp only [← Matrix.mul_kronecker_mul,
    Fus.printedFMatrix_mul_inversePrintedFMatrix, Matrix.one_mul,
    Matrix.one_kronecker_one]
  change (Matrix.blockDiagonal'
    (1 : (g : Λ) → Matrix
      (Fus.RightTripleMultiplicity a b c g × Fin (Fus.fusionMultiplicity g d e))
      (Fus.RightTripleMultiplicity a b c g × Fin (Fus.fusionMultiplicity g d e)) ℂ)).submatrix
        _ _ = 1
  rw [Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]

/-- The actual fourfold coordinate changes satisfy the mixed-orientation
pentagon `E D A⁻¹ = C B`. This is obtained from the proved ordinary pentagon,
not by adding a coherence field to the fusion data. -/
theorem twoEdgePrintedFMatrix_mul_leftInnerToLeftAssocInverse (a b c d e : Λ) :
    Fus.twoEdgePrintedFMatrix a b c d e *
        Fus.leftInnerToLeftAssocInversePrintedFMatrix a b c d e =
      Fus.middleToRightAssocPrintedFMatrix a b c d e *
        Fus.leftInnerToMiddlePrintedFMatrix a b c d e := by
  rw [← Fus.threeEdgePrintedFMatrix_eq_twoEdgePrintedFMatrix,
    threeEdgePrintedFMatrix, Matrix.mul_assoc,
    Fus.leftAssocToLeftInner_mul_leftInnerToLeftAssocInverse, Matrix.mul_one]

end MPOTensor.CompleteZipperFusionFamily

end

section

open scoped Matrix BigOperators Kronecker
open Matrix

namespace MPOTensor.CompleteZipperFusionFamily

universe u v

variable {Λ : Type u} [Fintype Λ] [DecidableEq Λ]
  {α : Type v} [Fintype α] [DecidableEq α]
  (Fus : CompleteZipperFusionFamily Λ α)

/-- An entry of `⊕ₖ G k ⊗ 1` with equal block and spectator labels. -/
private theorem blockDiagonal_kronecker_one_apply {K : Type*} {I J : K → Type*}
    [DecidableEq K] (N : K → Type*) [∀ k, DecidableEq (N k)] (G : ∀ k, Matrix (I k) (J k) ℂ)
    (k : K) (i : I k) (j : J k) (n : N k) :
    blockDiagonal' (fun k ↦ G k ⊗ₖ (1 : Matrix (N k) (N k) ℂ)) ⟨k, (i, n)⟩ ⟨k, (j, n)⟩ =
      G k i j := by
  rw [blockDiagonal'_apply_eq, kroneckerMap_apply, one_apply_eq, mul_one]

/-- An entry of `⊕ₖ 1 ⊗ G k` with equal block and spectator labels. -/
private theorem blockDiagonal_one_kronecker_apply {K : Type*} {I J : K → Type*}
    [DecidableEq K] (N : K → Type*) [∀ k, DecidableEq (N k)] (G : ∀ k, Matrix (I k) (J k) ℂ)
    (k : K) (i : I k) (j : J k) (n : N k) :
    blockDiagonal' (fun k ↦ (1 : Matrix (N k) (N k) ℂ) ⊗ₖ G k) ⟨k, (n, i)⟩ ⟨k, (n, j)⟩ =
      G k i j := by
  rw [blockDiagonal'_apply_eq, kroneckerMap_apply, one_apply_eq, one_mul]

/-- The matrix `⊕ₖ G k ⊗ 1` preserves the block and spectator labels. -/
private theorem eq_of_blockDiagonal_kronecker_one_ne_zero {K : Type*} {I J N : K → Type*}
    [DecidableEq K] [∀ k, DecidableEq (N k)] {G : ∀ k, Matrix (I k) (J k) ℂ}
    {p : (k : K) × (I k × N k)} {q : (k : K) × (J k × N k)}
    (h : blockDiagonal' (fun k ↦ G k ⊗ₖ (1 : Matrix (N k) (N k) ℂ)) p q ≠ 0) :
    (⟨p.1, p.2.2⟩ : (k : K) × N k) = ⟨q.1, q.2.2⟩ := by
  obtain ⟨k, i, n⟩ := p
  obtain ⟨l, j, m⟩ := q
  obtain rfl : k = l := by_contra fun hk ↦ h (blockDiagonal'_apply_ne _ _ _ hk)
  rw [blockDiagonal'_apply_eq, kroneckerMap_apply] at h
  obtain rfl : n = m := by_contra fun hn ↦ h (by rw [one_apply_ne hn, mul_zero])
  rfl

/-- The matrix `⊕ₖ 1 ⊗ G k` preserves the block and spectator labels. -/
private theorem eq_of_blockDiagonal_one_kronecker_ne_zero {K : Type*} {I J N : K → Type*}
    [DecidableEq K] [∀ k, DecidableEq (N k)] {G : ∀ k, Matrix (I k) (J k) ℂ}
    {p : (k : K) × (N k × I k)} {q : (k : K) × (N k × J k)}
    (h : blockDiagonal' (fun k ↦ (1 : Matrix (N k) (N k) ℂ) ⊗ₖ G k) p q ≠ 0) :
    (⟨p.1, p.2.1⟩ : (k : K) × N k) = ⟨q.1, q.2.1⟩ := by
  obtain ⟨k, n, i⟩ := p
  obtain ⟨l, m, j⟩ := q
  obtain rfl : k = l := by_contra fun hk ↦ h (blockDiagonal'_apply_ne _ _ _ hk)
  rw [blockDiagonal'_apply_eq, kroneckerMap_apply] at h
  obtain rfl : n = m := by_contra fun hn ↦ h (by rw [one_apply_ne hn, zero_mul])
  rfl

/-- The indexed mixed pentagon for the actual complete-zipper comparisons.

The summation on the left runs over the intermediate label `k` and its three
multiplicities. The sum on the right runs only over the multiplicity of
`f d -> i`. All sums are over their exact finite spaces, including empty
ones. Forward entries use right-tree rows and left-tree columns; the single
inverse entry uses the opposite orientation.

Source: GLM23, `coupledpent`, lines 554--562, with the multiplicity-index
correction recorded above. -/
theorem printedFMatrix_mixed_pentagon
    (a b c d e f g j i : Λ)
    (sigma : Fin (Fus.fusionMultiplicity b c f))
    (lambda : Fin (Fus.fusionMultiplicity a f g))
    (rho : Fin (Fus.fusionMultiplicity g d e))
    (gamma : Fin (Fus.fusionMultiplicity c d j))
    (delta : Fin (Fus.fusionMultiplicity b j i))
    (kappa : Fin (Fus.fusionMultiplicity a i e)) :
    (∑ k : Λ, ∑ tau : Fin (Fus.fusionMultiplicity k j e),
      ∑ mu : Fin (Fus.fusionMultiplicity a b k),
      ∑ nu : Fin (Fus.fusionMultiplicity k c g),
        Fus.printedFMatrix a b j e ⟨i, delta, kappa⟩ ⟨k, mu, tau⟩ *
          Fus.printedFMatrix k c d e ⟨j, gamma, tau⟩ ⟨g, nu, rho⟩ *
          Fus.inversePrintedFMatrix a b c g ⟨k, mu, nu⟩
            ⟨f, sigma, lambda⟩) =
      ∑ omega : Fin (Fus.fusionMultiplicity f d i),
        Fus.printedFMatrix b c d i ⟨j, gamma, delta⟩ ⟨f, sigma, omega⟩ *
          Fus.printedFMatrix a f d e ⟨i, omega, kappa⟩ ⟨g, lambda, rho⟩ := by
  classical
  -- These entry formulas are definitionally the five public lifted matrices.
  -- Spelling out their coordinates avoids naming the private path equivalences.
  let E : Matrix (Fus.FourfoldRightAssocMultiplicity a b c d e)
      (Fus.FourfoldPairMultiplicity a b c d e) ℂ :=
    fun ⟨j', i', gamma', delta', kappa'⟩ ⟨k, j'', mu, gamma'', tau⟩ =>
      (Matrix.blockDiagonal' fun t => Fus.printedFMatrix a b t e ⊗ₖ
        (1 : Matrix (Fin (Fus.fusionMultiplicity c d t))
          (Fin (Fus.fusionMultiplicity c d t)) ℂ))
        ⟨j', ⟨i', delta', kappa'⟩, gamma'⟩ ⟨j'', ⟨k, mu, tau⟩, gamma''⟩
  let D : Matrix (Fus.FourfoldPairMultiplicity a b c d e)
      (Fus.FourfoldLeftAssocMultiplicity a b c d e) ℂ :=
    fun ⟨k, j', mu, gamma', tau⟩ ⟨k', g', mu', nu, rho'⟩ =>
      (Matrix.blockDiagonal' fun t =>
        (1 : Matrix (Fin (Fus.fusionMultiplicity a b t))
          (Fin (Fus.fusionMultiplicity a b t)) ℂ) ⊗ₖ Fus.printedFMatrix t c d e)
        ⟨k, mu, ⟨j', gamma', tau⟩⟩ ⟨k', mu', ⟨g', nu, rho'⟩⟩
  let Q : Matrix (Fus.FourfoldLeftAssocMultiplicity a b c d e)
      (Fus.FourfoldLeftInnerMultiplicity a b c d e) ℂ :=
    fun ⟨k, g', mu, nu, rho'⟩ ⟨f', g'', sigma', lambda', rho''⟩ =>
      (Matrix.blockDiagonal' fun t => Fus.inversePrintedFMatrix a b c t ⊗ₖ
        (1 : Matrix (Fin (Fus.fusionMultiplicity t d e))
          (Fin (Fus.fusionMultiplicity t d e)) ℂ))
        ⟨g', ⟨k, mu, nu⟩, rho'⟩ ⟨g'', ⟨f', sigma', lambda'⟩, rho''⟩
  let C : Matrix (Fus.FourfoldRightAssocMultiplicity a b c d e)
      (Fus.FourfoldMiddleMultiplicity a b c d e) ℂ :=
    fun ⟨j', i', gamma', delta', kappa'⟩ ⟨f', i'', sigma', omega, kappa''⟩ =>
      (Matrix.blockDiagonal' fun t => Fus.printedFMatrix b c d t ⊗ₖ
        (1 : Matrix (Fin (Fus.fusionMultiplicity a t e))
          (Fin (Fus.fusionMultiplicity a t e)) ℂ))
        ⟨i', ⟨j', gamma', delta'⟩, kappa'⟩ ⟨i'', ⟨f', sigma', omega⟩, kappa''⟩
  let B : Matrix (Fus.FourfoldMiddleMultiplicity a b c d e)
      (Fus.FourfoldLeftInnerMultiplicity a b c d e) ℂ :=
    fun ⟨f', i', sigma', omega, kappa'⟩ ⟨f'', g', sigma'', lambda', rho'⟩ =>
      (Matrix.blockDiagonal' fun t =>
        (1 : Matrix (Fin (Fus.fusionMultiplicity b c t))
          (Fin (Fus.fusionMultiplicity b c t)) ℂ) ⊗ₖ Fus.printedFMatrix a t d e)
        ⟨f', sigma', ⟨i', omega, kappa'⟩⟩ ⟨f'', sigma'', ⟨g', lambda', rho'⟩⟩
  have h := congrArg
    (fun M => M ⟨j, i, gamma, delta, kappa⟩ ⟨f, g, sigma, lambda, rho⟩)
    (Fus.twoEdgePrintedFMatrix_mul_leftInnerToLeftAssocInverse a b c d e)
  change ((E * D) * Q) ⟨j, i, gamma, delta, kappa⟩
      ⟨f, g, sigma, lambda, rho⟩ =
    (C * B) ⟨j, i, gamma, delta, kappa⟩ ⟨f, g, sigma, lambda, rho⟩ at h
  rw [Matrix.mul_assoc] at h
  change
    (∑ y : Fus.FourfoldPairMultiplicity a b c d e,
      E ⟨j, i, gamma, delta, kappa⟩ y *
        ∑ x : Fus.FourfoldLeftAssocMultiplicity a b c d e,
          D y x * Q x ⟨f, g, sigma, lambda, rho⟩) =
      ∑ z : Fus.FourfoldMiddleMultiplicity a b c d e,
        C ⟨j, i, gamma, delta, kappa⟩ z *
          B z ⟨f, g, sigma, lambda, rho⟩ at h
  have hR : (∑ omega, C ⟨j, i, gamma, delta, kappa⟩ ⟨f, i, sigma, omega, kappa⟩ *
      B ⟨f, i, sigma, omega, kappa⟩ ⟨f, g, sigma, lambda, rho⟩) = _ :=
    Fintype.sum_of_injective (fun omega : Fin (Fus.fusionMultiplicity f d i) ↦
      (⟨f, i, sigma, omega, kappa⟩ : Fus.FourfoldMiddleMultiplicity a b c d e))
      (fun _ _ h ↦ by cases h; rfl) _ (fun z ↦ C ⟨j, i, gamma, delta, kappa⟩ z *
        B z ⟨f, g, sigma, lambda, rho⟩) (fun z hz ↦ by
          by_contra h0
          obtain ⟨f', i', sigma', omega, kappa'⟩ := z
          cases eq_of_blockDiagonal_kronecker_one_ne_zero (left_ne_zero_of_mul h0)
          cases eq_of_blockDiagonal_one_kronecker_ne_zero (right_ne_zero_of_mul h0)
          exact hz ⟨omega, rfl⟩) fun _ ↦ rfl
  have hD (k : Λ) (mu : Fin (Fus.fusionMultiplicity a b k))
      (tau : Fin (Fus.fusionMultiplicity k j e)) :
      (∑ nu, D ⟨k, j, mu, gamma, tau⟩ ⟨k, g, mu, nu, rho⟩ *
        Q ⟨k, g, mu, nu, rho⟩ ⟨f, g, sigma, lambda, rho⟩) = _ :=
    Fintype.sum_of_injective (fun nu : Fin (Fus.fusionMultiplicity k c g) ↦
      (⟨k, g, mu, nu, rho⟩ : Fus.FourfoldLeftAssocMultiplicity a b c d e))
      (fun _ _ h ↦ by cases h; rfl) _ (fun x ↦ D ⟨k, j, mu, gamma, tau⟩ x *
        Q x ⟨f, g, sigma, lambda, rho⟩) (fun x hx ↦ by
          by_contra h0
          obtain ⟨k', g', mu', nu, rho'⟩ := x
          cases eq_of_blockDiagonal_one_kronecker_ne_zero (left_ne_zero_of_mul h0)
          cases eq_of_blockDiagonal_kronecker_one_ne_zero (right_ne_zero_of_mul h0)
          exact hx ⟨nu, rfl⟩) fun _ ↦ rfl
  have hE : (∑ w : (k : Λ) × (Fin (Fus.fusionMultiplicity a b k) ×
      Fin (Fus.fusionMultiplicity k j e)),
      E ⟨j, i, gamma, delta, kappa⟩ ⟨w.1, j, w.2.1, gamma, w.2.2⟩ *
        ∑ x, D ⟨w.1, j, w.2.1, gamma, w.2.2⟩ x * Q x ⟨f, g, sigma, lambda, rho⟩) = _ :=
    Fintype.sum_of_injective (fun w ↦
      (⟨w.1, j, w.2.1, gamma, w.2.2⟩ : Fus.FourfoldPairMultiplicity a b c d e))
      (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl) _
      (fun y ↦ E ⟨j, i, gamma, delta, kappa⟩ y *
        ∑ x, D y x * Q x ⟨f, g, sigma, lambda, rho⟩) (fun y hy ↦ by
          by_contra h0
          obtain ⟨k', j', mu', gamma', tau'⟩ := y
          cases eq_of_blockDiagonal_kronecker_one_ne_zero (left_ne_zero_of_mul h0)
          exact hy ⟨⟨k', mu', tau'⟩, rfl⟩) fun _ ↦ rfl
  refine Eq.trans ?_ (hE.trans (h.trans (hR.symm.trans ?_)))
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr₂ fun mu _ tau _ ↦ ?_
    rw [← hD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun nu _ ↦ (mul_assoc _ _ _).trans ?_
    refine congrArg₂ (· * ·) (Eq.symm ?_) (congrArg₂ (· * ·) (Eq.symm ?_) (Eq.symm ?_))
    · exact blockDiagonal_kronecker_one_apply (fun t ↦ Fin (Fus.fusionMultiplicity c d t))
        (fun t ↦ Fus.printedFMatrix a b t e) j ⟨i, delta, kappa⟩ ⟨k, mu, tau⟩ gamma
    · exact blockDiagonal_one_kronecker_apply (fun t ↦ Fin (Fus.fusionMultiplicity a b t))
        (fun t ↦ Fus.printedFMatrix t c d e) k ⟨j, gamma, tau⟩ ⟨g, nu, rho⟩ mu
    · exact blockDiagonal_kronecker_one_apply (fun t ↦ Fin (Fus.fusionMultiplicity t d e))
        (fun t ↦ Fus.inversePrintedFMatrix a b c t) g ⟨k, mu, nu⟩ ⟨f, sigma, lambda⟩ rho
  · refine Finset.sum_congr rfl fun omega _ ↦ congrArg₂ (· * ·) ?_ ?_
    · exact blockDiagonal_kronecker_one_apply (fun t ↦ Fin (Fus.fusionMultiplicity a t e))
        (fun t ↦ Fus.printedFMatrix b c d t) i ⟨j, gamma, delta⟩ ⟨f, sigma, omega⟩ kappa
    · exact blockDiagonal_one_kronecker_apply (fun t ↦ Fin (Fus.fusionMultiplicity b c t))
        (fun t ↦ Fus.printedFMatrix a t d e) f ⟨i, omega, kappa⟩ ⟨g, lambda, rho⟩ sigma

end MPOTensor.CompleteZipperFusionFamily

end
