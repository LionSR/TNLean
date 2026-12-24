/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Fusion.CompleteZipperFusionFourfold
public import TNLean.MPS.Operator.Fusion.CompleteZipperFusionInverse
import QICLean.Algebra.Combinatorics.FinSumPermutation
import QICLean.Algebra.Matrix.KroneckerEmbed

/-!
# Pentagon coherence for complete zipper fusion data

The five elementary printed $F$-moves identify the two paths between the fully left- and
fully right-associated fourfold fusion trees.  Cancelling the common right-associated
synthesis map proves equality of the forward composites.  The inverse edges then give the
literal upper/lower index placement of the pentagon printed in arXiv:1511.08090.
The multiplicities are those of `CompleteZipperFusionFamily`, not the positive-diagonal
weighted coordinates of `BNTFusionIsometryFamily`.

**Local fix (equation `pentagoneq`):** The source prints the entries in equation
`pentagoneq` with the opposite upper/lower placement from equation `Fmove`.  The forward edges
follow `Fmove`, with right-tree rows and left-tree columns.  The literal index placement in
`pentagoneq` therefore belongs to the inverse edges.  This correction is documented in
`docs/paper-gaps/cpgsv17_blocked_chi_uniformity.tex`.

## References

* arXiv:1511.08090, `AnyonsPEPS.tex`, equations `Fmove` and `pentagoneq`, lines 248--299.
* arXiv:1606.00608, Theorem 4.14 and the discussion at lines 995--999.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker
open Matrix

namespace MPOTensor.CompleteZipperFusionFamily

universe u v

variable {Λ : Type u} [Fintype Λ] [DecidableEq Λ]
variable {α : Type v} [Fintype α] [DecidableEq α]
variable (Fus : CompleteZipperFusionFamily Λ α)

/-! ### Regroupings for the five printed `F`-moves -/

/-- The left-associated fusion trees, grouped by the intermediate label `g` of the first three
factors. -/
def leftPathFirstSourceEquiv (a b c d e : Λ) :
    Fus.FourfoldLeftAssocMultiplicity a b c d e ≃
      (g : Λ) × (Fus.LeftTripleMultiplicity a b c g ×
        Fin (Fus.fusionMultiplicity g d e)) where
  toFun
    | ⟨f, g, mu, nu, rho⟩ => ⟨g, ⟨⟨f, mu, nu⟩, rho⟩⟩
  invFun
    | ⟨g, ⟨⟨f, mu, nu⟩, rho⟩⟩ => ⟨f, g, mu, nu, rho⟩
  left_inv := by rintro ⟨f, g, mu, nu, rho⟩; rfl
  right_inv := by rintro ⟨g, ⟨⟨f, mu, nu⟩, rho⟩⟩; rfl

/-- The trees with inner fusion of `b` and `c` on the left, grouped by the label `g` of the first
three factors. -/
def leftPathFirstTargetEquiv (a b c d e : Λ) :
    Fus.FourfoldLeftInnerMultiplicity a b c d e ≃
      (g : Λ) × (Fus.RightTripleMultiplicity a b c g ×
        Fin (Fus.fusionMultiplicity g d e)) where
  toFun
    | ⟨h, g, sigma, lambda, rho⟩ => ⟨g, ⟨⟨h, sigma, lambda⟩, rho⟩⟩
  invFun
    | ⟨g, ⟨⟨h, sigma, lambda⟩, rho⟩⟩ => ⟨h, g, sigma, lambda, rho⟩
  left_inv := by rintro ⟨h, g, sigma, lambda, rho⟩; rfl
  right_inv := by rintro ⟨g, ⟨⟨h, sigma, lambda⟩, rho⟩⟩; rfl

/-- The trees with inner fusion of `b` and `c` on the left, grouped by the label `h` of that fusion.
-/
def leftPathSecondSourceEquiv (a b c d e : Λ) :
    Fus.FourfoldLeftInnerMultiplicity a b c d e ≃
      (h : Λ) × (Fin (Fus.fusionMultiplicity b c h) ×
        Fus.LeftTripleMultiplicity a h d e) where
  toFun
    | ⟨h, g, sigma, lambda, rho⟩ => ⟨h, ⟨sigma, ⟨g, lambda, rho⟩⟩⟩
  invFun
    | ⟨h, ⟨sigma, ⟨g, lambda, rho⟩⟩⟩ => ⟨h, g, sigma, lambda, rho⟩
  left_inv := by rintro ⟨h, g, sigma, lambda, rho⟩; rfl
  right_inv := by rintro ⟨h, ⟨sigma, ⟨g, lambda, rho⟩⟩⟩; rfl

/-- The trees with middle fusion, grouped by the label `h` of the fusion of `b` and `c`. -/
def leftPathSecondTargetEquiv (a b c d e : Λ) :
    Fus.FourfoldMiddleMultiplicity a b c d e ≃
      (h : Λ) × (Fin (Fus.fusionMultiplicity b c h) ×
        Fus.RightTripleMultiplicity a h d e) where
  toFun
    | ⟨h, i, sigma, omega, kappa⟩ => ⟨h, ⟨sigma, ⟨i, omega, kappa⟩⟩⟩
  invFun
    | ⟨h, ⟨sigma, ⟨i, omega, kappa⟩⟩⟩ => ⟨h, i, sigma, omega, kappa⟩
  left_inv := by rintro ⟨h, i, sigma, omega, kappa⟩; rfl
  right_inv := by rintro ⟨h, ⟨sigma, ⟨i, omega, kappa⟩⟩⟩; rfl

/-- The trees with middle fusion, grouped by the label `i` of the last three factors. -/
def leftPathThirdSourceEquiv (a b c d e : Λ) :
    Fus.FourfoldMiddleMultiplicity a b c d e ≃
      (i : Λ) × (Fus.LeftTripleMultiplicity b c d i ×
        Fin (Fus.fusionMultiplicity a i e)) where
  toFun
    | ⟨h, i, sigma, omega, kappa⟩ => ⟨i, ⟨⟨h, sigma, omega⟩, kappa⟩⟩
  invFun
    | ⟨i, ⟨⟨h, sigma, omega⟩, kappa⟩⟩ => ⟨h, i, sigma, omega, kappa⟩
  left_inv := by rintro ⟨h, i, sigma, omega, kappa⟩; rfl
  right_inv := by rintro ⟨i, ⟨⟨h, sigma, omega⟩, kappa⟩⟩; rfl

/-- The right-associated fusion trees, grouped by the intermediate label `i` of the last three
factors. -/
def leftPathThirdTargetEquiv (a b c d e : Λ) :
    Fus.FourfoldRightAssocMultiplicity a b c d e ≃
      (i : Λ) × (Fus.RightTripleMultiplicity b c d i ×
        Fin (Fus.fusionMultiplicity a i e)) where
  toFun
    | ⟨j, i, gamma, delta, kappa⟩ => ⟨i, ⟨⟨j, gamma, delta⟩, kappa⟩⟩
  invFun
    | ⟨i, ⟨⟨j, gamma, delta⟩, kappa⟩⟩ => ⟨j, i, gamma, delta, kappa⟩
  left_inv := by rintro ⟨j, i, gamma, delta, kappa⟩; rfl
  right_inv := by rintro ⟨i, ⟨⟨j, gamma, delta⟩, kappa⟩⟩; rfl

/-- The left-associated fusion trees, grouped by the label `f` of the fusion of `a` and `b`. -/
def rightPathFirstSourceEquiv (a b c d e : Λ) :
    Fus.FourfoldLeftAssocMultiplicity a b c d e ≃
      (f : Λ) × (Fin (Fus.fusionMultiplicity a b f) ×
        Fus.LeftTripleMultiplicity f c d e) where
  toFun
    | ⟨f, g, mu, nu, rho⟩ => ⟨f, ⟨mu, ⟨g, nu, rho⟩⟩⟩
  invFun
    | ⟨f, ⟨mu, ⟨g, nu, rho⟩⟩⟩ => ⟨f, g, mu, nu, rho⟩
  left_inv := by rintro ⟨f, g, mu, nu, rho⟩; rfl
  right_inv := by rintro ⟨f, ⟨mu, ⟨g, nu, rho⟩⟩⟩; rfl

/-- The trees of two fused pairs, grouped by the label `f` of the fusion of `a` and `b`. -/
def rightPathFirstTargetEquiv (a b c d e : Λ) :
    Fus.FourfoldPairMultiplicity a b c d e ≃
      (f : Λ) × (Fin (Fus.fusionMultiplicity a b f) ×
        Fus.RightTripleMultiplicity f c d e) where
  toFun
    | ⟨f, j, mu, gamma, tau⟩ => ⟨f, ⟨mu, ⟨j, gamma, tau⟩⟩⟩
  invFun
    | ⟨f, ⟨mu, ⟨j, gamma, tau⟩⟩⟩ => ⟨f, j, mu, gamma, tau⟩
  left_inv := by rintro ⟨f, j, mu, gamma, tau⟩; rfl
  right_inv := by rintro ⟨f, ⟨mu, ⟨j, gamma, tau⟩⟩⟩; rfl

/-- The trees of two fused pairs, grouped by the label `j` of the fusion of `c` and `d`. -/
def rightPathSecondSourceEquiv (a b c d e : Λ) :
    Fus.FourfoldPairMultiplicity a b c d e ≃
      (j : Λ) × (Fus.LeftTripleMultiplicity a b j e ×
        Fin (Fus.fusionMultiplicity c d j)) where
  toFun
    | ⟨f, j, mu, gamma, tau⟩ => ⟨j, ⟨⟨f, mu, tau⟩, gamma⟩⟩
  invFun
    | ⟨j, ⟨⟨f, mu, tau⟩, gamma⟩⟩ => ⟨f, j, mu, gamma, tau⟩
  left_inv := by rintro ⟨f, j, mu, gamma, tau⟩; rfl
  right_inv := by rintro ⟨j, ⟨⟨f, mu, tau⟩, gamma⟩⟩; rfl

/-- The right-associated fusion trees, grouped by the label `j` of the fusion of `c` and `d`. -/
def rightPathSecondTargetEquiv (a b c d e : Λ) :
    Fus.FourfoldRightAssocMultiplicity a b c d e ≃
      (j : Λ) × (Fus.RightTripleMultiplicity a b j e ×
        Fin (Fus.fusionMultiplicity c d j)) where
  toFun
    | ⟨j, i, gamma, delta, kappa⟩ => ⟨j, ⟨⟨i, delta, kappa⟩, gamma⟩⟩
  invFun
    | ⟨j, ⟨⟨i, delta, kappa⟩, gamma⟩⟩ => ⟨j, i, gamma, delta, kappa⟩
  left_inv := by rintro ⟨j, i, gamma, delta, kappa⟩; rfl
  right_inv := by rintro ⟨j, ⟨⟨i, delta, kappa⟩, gamma⟩⟩; rfl

/-! ### The five lifted printed `F`-matrices -/

/-- The `F^{abc}_g` edge from `(((a b) c) d) -> e` to `((a (b c)) d) -> e`.

Source: arXiv:1511.08090, equation `Fmove`, lines 248--251, and the first factor of
equation `pentagoneq`, lines 280--281. -/
noncomputable def leftAssocToLeftInnerPrintedFMatrix (a b c d e : Λ) :
    Matrix (Fus.FourfoldLeftInnerMultiplicity a b c d e)
      (Fus.FourfoldLeftAssocMultiplicity a b c d e) ℂ :=
  (Matrix.blockDiagonal' fun g => Fus.printedFMatrix a b c g ⊗ₖ
    (1 : Matrix (Fin (Fus.fusionMultiplicity g d e))
      (Fin (Fus.fusionMultiplicity g d e)) ℂ)).submatrix
        (Fus.leftPathFirstTargetEquiv a b c d e)
        (Fus.leftPathFirstSourceEquiv a b c d e)

/-- The `F^{ahd}_e` edge from `((a (b c)) d) -> e` to `a ((b c) d) -> e`.

Source: arXiv:1511.08090, equation `Fmove`, lines 248--251, and the second factor of
equation `pentagoneq`, lines 280--281. -/
noncomputable def leftInnerToMiddlePrintedFMatrix (a b c d e : Λ) :
    Matrix (Fus.FourfoldMiddleMultiplicity a b c d e)
      (Fus.FourfoldLeftInnerMultiplicity a b c d e) ℂ :=
  (Matrix.blockDiagonal' fun h =>
    (1 : Matrix (Fin (Fus.fusionMultiplicity b c h))
      (Fin (Fus.fusionMultiplicity b c h)) ℂ) ⊗ₖ Fus.printedFMatrix a h d e).submatrix
        (Fus.leftPathSecondTargetEquiv a b c d e)
        (Fus.leftPathSecondSourceEquiv a b c d e)

/-- The `F^{bcd}_i` edge from `a ((b c) d) -> e` to `a (b (c d)) -> e`.

Source: arXiv:1511.08090, equation `Fmove`, lines 248--251, and the third factor of
equation `pentagoneq`, lines 280--281. -/
noncomputable def middleToRightAssocPrintedFMatrix (a b c d e : Λ) :
    Matrix (Fus.FourfoldRightAssocMultiplicity a b c d e)
      (Fus.FourfoldMiddleMultiplicity a b c d e) ℂ :=
  (Matrix.blockDiagonal' fun i => Fus.printedFMatrix b c d i ⊗ₖ
    (1 : Matrix (Fin (Fus.fusionMultiplicity a i e))
      (Fin (Fus.fusionMultiplicity a i e)) ℂ)).submatrix
        (Fus.leftPathThirdTargetEquiv a b c d e)
        (Fus.leftPathThirdSourceEquiv a b c d e)

/-- The `F^{fcd}_e` edge from `(((a b) c) d) -> e` to `(a b) (c d) -> e`.

Source: arXiv:1511.08090, equation `Fmove`, lines 248--251, and the first factor on the
right-hand side of equation `pentagoneq`, lines 282--283. -/
noncomputable def leftAssocToPairPrintedFMatrix (a b c d e : Λ) :
    Matrix (Fus.FourfoldPairMultiplicity a b c d e)
      (Fus.FourfoldLeftAssocMultiplicity a b c d e) ℂ :=
  (Matrix.blockDiagonal' fun f =>
    (1 : Matrix (Fin (Fus.fusionMultiplicity a b f))
      (Fin (Fus.fusionMultiplicity a b f)) ℂ) ⊗ₖ Fus.printedFMatrix f c d e).submatrix
        (Fus.rightPathFirstTargetEquiv a b c d e)
        (Fus.rightPathFirstSourceEquiv a b c d e)

/-- The `F^{abj}_e` edge from `(a b) (c d) -> e` to `a (b (c d)) -> e`.

Source: arXiv:1511.08090, equation `Fmove`, lines 248--251, and the second factor on the
right-hand side of equation `pentagoneq`, lines 282--283. -/
noncomputable def pairToRightAssocPrintedFMatrix (a b c d e : Λ) :
    Matrix (Fus.FourfoldRightAssocMultiplicity a b c d e)
      (Fus.FourfoldPairMultiplicity a b c d e) ℂ :=
  (Matrix.blockDiagonal' fun j => Fus.printedFMatrix a b j e ⊗ₖ
    (1 : Matrix (Fin (Fus.fusionMultiplicity c d j))
      (Fin (Fus.fusionMultiplicity c d j)) ℂ)).submatrix
        (Fus.rightPathSecondTargetEquiv a b c d e)
        (Fus.rightPathSecondSourceEquiv a b c d e)

/-! ### The five lifted inverse-orientation `F`-matrices -/

/-- The inverse-orientation `F^{abc}_g` edge from the left-inner tree to
the left-associated tree.

Source: arXiv:1511.08090, equation `pentagoneq`, lines 279--283. -/
noncomputable def leftInnerToLeftAssocInversePrintedFMatrix (a b c d e : Λ) :
    Matrix (Fus.FourfoldLeftAssocMultiplicity a b c d e)
      (Fus.FourfoldLeftInnerMultiplicity a b c d e) ℂ :=
  (Matrix.blockDiagonal' fun g => Fus.inversePrintedFMatrix a b c g ⊗ₖ
    (1 : Matrix (Fin (Fus.fusionMultiplicity g d e))
      (Fin (Fus.fusionMultiplicity g d e)) ℂ)).submatrix
        (Fus.leftPathFirstSourceEquiv a b c d e)
        (Fus.leftPathFirstTargetEquiv a b c d e)

/-- The inverse-orientation `F^{ahd}_e` edge from the middle tree to the
left-inner tree.

Source: arXiv:1511.08090, equation `pentagoneq`, lines 279--283. -/
noncomputable def middleToLeftInnerInversePrintedFMatrix (a b c d e : Λ) :
    Matrix (Fus.FourfoldLeftInnerMultiplicity a b c d e)
      (Fus.FourfoldMiddleMultiplicity a b c d e) ℂ :=
  (Matrix.blockDiagonal' fun h =>
    (1 : Matrix (Fin (Fus.fusionMultiplicity b c h))
      (Fin (Fus.fusionMultiplicity b c h)) ℂ) ⊗ₖ
        Fus.inversePrintedFMatrix a h d e).submatrix
          (Fus.leftPathSecondSourceEquiv a b c d e)
          (Fus.leftPathSecondTargetEquiv a b c d e)

/-- The inverse-orientation `F^{bcd}_i` edge from the right-associated tree
to the middle tree.

Source: arXiv:1511.08090, equation `pentagoneq`, lines 279--283. -/
noncomputable def rightAssocToMiddleInversePrintedFMatrix (a b c d e : Λ) :
    Matrix (Fus.FourfoldMiddleMultiplicity a b c d e)
      (Fus.FourfoldRightAssocMultiplicity a b c d e) ℂ :=
  (Matrix.blockDiagonal' fun i => Fus.inversePrintedFMatrix b c d i ⊗ₖ
    (1 : Matrix (Fin (Fus.fusionMultiplicity a i e))
      (Fin (Fus.fusionMultiplicity a i e)) ℂ)).submatrix
        (Fus.leftPathThirdSourceEquiv a b c d e)
        (Fus.leftPathThirdTargetEquiv a b c d e)

/-- The inverse-orientation `F^{fcd}_e` edge from the pair tree to the
left-associated tree.

Source: arXiv:1511.08090, equation `pentagoneq`, lines 279--283. -/
noncomputable def pairToLeftAssocInversePrintedFMatrix (a b c d e : Λ) :
    Matrix (Fus.FourfoldLeftAssocMultiplicity a b c d e)
      (Fus.FourfoldPairMultiplicity a b c d e) ℂ :=
  (Matrix.blockDiagonal' fun f =>
    (1 : Matrix (Fin (Fus.fusionMultiplicity a b f))
      (Fin (Fus.fusionMultiplicity a b f)) ℂ) ⊗ₖ
        Fus.inversePrintedFMatrix f c d e).submatrix
          (Fus.rightPathFirstSourceEquiv a b c d e)
          (Fus.rightPathFirstTargetEquiv a b c d e)

/-- The inverse-orientation `F^{abj}_e` edge from the right-associated tree
to the pair tree.

Source: arXiv:1511.08090, equation `pentagoneq`, lines 279--283. -/
noncomputable def rightAssocToPairInversePrintedFMatrix (a b c d e : Λ) :
    Matrix (Fus.FourfoldPairMultiplicity a b c d e)
      (Fus.FourfoldRightAssocMultiplicity a b c d e) ℂ :=
  (Matrix.blockDiagonal' fun j => Fus.inversePrintedFMatrix a b j e ⊗ₖ
    (1 : Matrix (Fin (Fus.fusionMultiplicity c d j))
      (Fin (Fus.fusionMultiplicity c d j)) ℂ)).submatrix
        (Fus.rightPathSecondSourceEquiv a b c d e)
        (Fus.rightPathSecondTargetEquiv a b c d e)

/-- The three-edge printed-`F` composite from the fully left- to the fully right-associated tree.

Source: arXiv:1511.08090, equation `pentagoneq`, left-hand side, lines 280--281; its
orientation follows equation `Fmove`, lines 248--251. -/
noncomputable def threeEdgePrintedFMatrix (a b c d e : Λ) :
    Matrix (Fus.FourfoldRightAssocMultiplicity a b c d e)
      (Fus.FourfoldLeftAssocMultiplicity a b c d e) ℂ :=
  (Fus.middleToRightAssocPrintedFMatrix a b c d e *
    Fus.leftInnerToMiddlePrintedFMatrix a b c d e) *
      Fus.leftAssocToLeftInnerPrintedFMatrix a b c d e

/-- The two-edge printed-`F` composite from the fully left- to the fully right-associated tree.

Source: arXiv:1511.08090, equation `pentagoneq`, right-hand side, lines 282--283; its
orientation follows equation `Fmove`, lines 248--251. -/
noncomputable def twoEdgePrintedFMatrix (a b c d e : Λ) :
    Matrix (Fus.FourfoldRightAssocMultiplicity a b c d e)
      (Fus.FourfoldLeftAssocMultiplicity a b c d e) ℂ :=
  Fus.pairToRightAssocPrintedFMatrix a b c d e *
    Fus.leftAssocToPairPrintedFMatrix a b c d e

/-- The inverse-orientation composite along the three-edge path, from the
fully right- to the fully left-associated tree.

Source: arXiv:1511.08090, equation `pentagoneq`, lines 279--283. -/
noncomputable def threeEdgeInversePrintedFMatrix (a b c d e : Λ) :
    Matrix (Fus.FourfoldLeftAssocMultiplicity a b c d e)
      (Fus.FourfoldRightAssocMultiplicity a b c d e) ℂ :=
  Fus.leftInnerToLeftAssocInversePrintedFMatrix a b c d e *
    (Fus.middleToLeftInnerInversePrintedFMatrix a b c d e *
      Fus.rightAssocToMiddleInversePrintedFMatrix a b c d e)

/-- The inverse-orientation composite along the two-edge path, from the
fully right- to the fully left-associated tree.

Source: arXiv:1511.08090, equation `pentagoneq`, lines 279--283. -/
noncomputable def twoEdgeInversePrintedFMatrix (a b c d e : Λ) :
    Matrix (Fus.FourfoldLeftAssocMultiplicity a b c d e)
      (Fus.FourfoldRightAssocMultiplicity a b c d e) ℂ :=
  Fus.pairToLeftAssocInversePrintedFMatrix a b c d e *
    Fus.rightAssocToPairInversePrintedFMatrix a b c d e

private theorem rectangular_inverse_unique {l m : Type*}
    [Fintype l] [Fintype m] [DecidableEq l] [DecidableEq m]
    (A C : Matrix l m ℂ) (B : Matrix m l ℂ) (hAB : A * B = 1) (hBC : B * C = 1) :
    A = C := by
  calc
    A = A * 1 := (Matrix.mul_one A).symm
    _ = A * (B * C) := congrArg (A * ·) hBC.symm
    _ = (A * B) * C := (Matrix.mul_assoc A B C).symm
    _ = 1 * C := congrArg (· * C) hAB
    _ = C := Matrix.one_mul C

private theorem rightAssocToMiddleInverse_mul_middleToRightAssoc
    (a b c d e : Λ) :
    Fus.rightAssocToMiddleInversePrintedFMatrix a b c d e *
      Fus.middleToRightAssocPrintedFMatrix a b c d e = 1 := by
  unfold rightAssocToMiddleInversePrintedFMatrix
    middleToRightAssocPrintedFMatrix
  rw [Matrix.submatrix_mul_equiv _ _ _
      (Fus.leftPathThirdTargetEquiv a b c d e) _,
    ← Matrix.blockDiagonal'_mul]
  simp_rw [← Matrix.mul_kronecker_mul,
    Fus.inversePrintedFMatrix_mul_printedFMatrix, Matrix.one_mul,
    Matrix.one_kronecker_one]
  change (Matrix.blockDiagonal'
    (1 : (i : Λ) → Matrix
      (Fus.LeftTripleMultiplicity b c d i ×
        Fin (Fus.fusionMultiplicity a i e))
      (Fus.LeftTripleMultiplicity b c d i ×
        Fin (Fus.fusionMultiplicity a i e)) ℂ)).submatrix
          (Fus.leftPathThirdSourceEquiv a b c d e)
          (Fus.leftPathThirdSourceEquiv a b c d e) = 1
  rw [Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]

private theorem middleToLeftInnerInverse_mul_leftInnerToMiddle
    (a b c d e : Λ) :
    Fus.middleToLeftInnerInversePrintedFMatrix a b c d e *
      Fus.leftInnerToMiddlePrintedFMatrix a b c d e = 1 := by
  unfold middleToLeftInnerInversePrintedFMatrix
    leftInnerToMiddlePrintedFMatrix
  rw [Matrix.submatrix_mul_equiv _ _ _
      (Fus.leftPathSecondTargetEquiv a b c d e) _,
    ← Matrix.blockDiagonal'_mul]
  simp_rw [← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Fus.inversePrintedFMatrix_mul_printedFMatrix,
    Matrix.one_kronecker_one]
  change (Matrix.blockDiagonal'
    (1 : (h : Λ) → Matrix
      (Fin (Fus.fusionMultiplicity b c h) ×
        Fus.LeftTripleMultiplicity a h d e)
      (Fin (Fus.fusionMultiplicity b c h) ×
        Fus.LeftTripleMultiplicity a h d e) ℂ)).submatrix
          (Fus.leftPathSecondSourceEquiv a b c d e)
          (Fus.leftPathSecondSourceEquiv a b c d e) = 1
  rw [Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]

private theorem leftInnerToLeftAssocInverse_mul_leftAssocToLeftInner
    (a b c d e : Λ) :
    Fus.leftInnerToLeftAssocInversePrintedFMatrix a b c d e *
      Fus.leftAssocToLeftInnerPrintedFMatrix a b c d e = 1 := by
  unfold leftInnerToLeftAssocInversePrintedFMatrix
    leftAssocToLeftInnerPrintedFMatrix
  rw [Matrix.submatrix_mul_equiv _ _ _
      (Fus.leftPathFirstTargetEquiv a b c d e) _,
    ← Matrix.blockDiagonal'_mul]
  simp_rw [← Matrix.mul_kronecker_mul,
    Fus.inversePrintedFMatrix_mul_printedFMatrix, Matrix.one_mul,
    Matrix.one_kronecker_one]
  change (Matrix.blockDiagonal'
    (1 : (g : Λ) → Matrix
      (Fus.LeftTripleMultiplicity a b c g ×
        Fin (Fus.fusionMultiplicity g d e))
      (Fus.LeftTripleMultiplicity a b c g ×
        Fin (Fus.fusionMultiplicity g d e)) ℂ)).submatrix
          (Fus.leftPathFirstSourceEquiv a b c d e)
          (Fus.leftPathFirstSourceEquiv a b c d e) = 1
  rw [Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]

private theorem leftAssocToPair_mul_pairToLeftAssocInverse
    (a b c d e : Λ) :
    Fus.leftAssocToPairPrintedFMatrix a b c d e *
      Fus.pairToLeftAssocInversePrintedFMatrix a b c d e = 1 := by
  unfold leftAssocToPairPrintedFMatrix
    pairToLeftAssocInversePrintedFMatrix
  rw [Matrix.submatrix_mul_equiv _ _ _
      (Fus.rightPathFirstSourceEquiv a b c d e) _,
    ← Matrix.blockDiagonal'_mul]
  simp_rw [← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Fus.printedFMatrix_mul_inversePrintedFMatrix,
    Matrix.one_kronecker_one]
  change (Matrix.blockDiagonal'
    (1 : (f : Λ) → Matrix
      (Fin (Fus.fusionMultiplicity a b f) ×
        Fus.RightTripleMultiplicity f c d e)
      (Fin (Fus.fusionMultiplicity a b f) ×
        Fus.RightTripleMultiplicity f c d e) ℂ)).submatrix
          (Fus.rightPathFirstTargetEquiv a b c d e)
          (Fus.rightPathFirstTargetEquiv a b c d e) = 1
  rw [Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]

private theorem pairToRightAssoc_mul_rightAssocToPairInverse
    (a b c d e : Λ) :
    Fus.pairToRightAssocPrintedFMatrix a b c d e *
      Fus.rightAssocToPairInversePrintedFMatrix a b c d e = 1 := by
  unfold pairToRightAssocPrintedFMatrix
    rightAssocToPairInversePrintedFMatrix
  rw [Matrix.submatrix_mul_equiv _ _ _
      (Fus.rightPathSecondSourceEquiv a b c d e) _,
    ← Matrix.blockDiagonal'_mul]
  simp_rw [← Matrix.mul_kronecker_mul,
    Fus.printedFMatrix_mul_inversePrintedFMatrix, Matrix.one_mul,
    Matrix.one_kronecker_one]
  change (Matrix.blockDiagonal'
    (1 : (j : Λ) → Matrix
      (Fus.RightTripleMultiplicity a b j e ×
        Fin (Fus.fusionMultiplicity c d j))
      (Fus.RightTripleMultiplicity a b j e ×
        Fin (Fus.fusionMultiplicity c d j)) ℂ)).submatrix
          (Fus.rightPathSecondTargetEquiv a b c d e)
          (Fus.rightPathSecondTargetEquiv a b c d e) = 1
  rw [Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]

/-! ### Fourfold F-move identities -/

private theorem rightTripleSynthesis_mul_printedFMatrix_entry
    (a b c d e : Λ)
    (xa : Fin (Fus.bondDim a)) (xb : Fin (Fus.bondDim b))
    (xc : Fin (Fus.bondDim c))
    (mu : Fin (Fus.fusionMultiplicity a b e))
    (nu : Fin (Fus.fusionMultiplicity e c d))
    (z : Fin (Fus.bondDim d)) :
    (∑ t : Fus.RightTripleMultiplicity a b c d,
        (∑ y : Fin (Fus.bondDim t.1),
          Fus.fusionTensor b c t.1 t.2.1 (xb, xc) y *
            Fus.fusionTensor a t.1 d t.2.2 (xa, y) z) *
          Fus.printedFMatrix a b c d t ⟨e, mu, nu⟩) =
      ∑ y : Fin (Fus.bondDim e),
        Fus.fusionTensor a b e mu (xa, xb) y *
          Fus.fusionTensor e c d nu (y, xc) z := by
  have h := congrArg
    (fun M => M ⟨⟨xa, xb⟩, xc⟩ ⟨⟨e, mu, nu⟩, z⟩)
      (Fus.rightTripleSynthesis_mul_printedFMatrix a b c d)
  simpa only [Matrix.mul_apply, rightTripleSynthesis, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, leftTripleSynthesis] using h

/-- An identity between sums of products of two tensors, contracted with a vector `w` in its free
index. -/
private theorem sum_mul_contract_right {I Y' Z : Type*} [Fintype I] [Fintype Y'] [Fintype Z]
    {Y : I → Type*} [∀ i, Fintype (Y i)] {A : ∀ i, Y i → ℂ} {B : ∀ i, Y i → Z → ℂ} {G : I → ℂ}
    {A' : Y' → ℂ} {B' : Y' → Z → ℂ} (w : Z → ℂ)
    (h : ∀ z, ∑ i, (∑ y, A i y * B i y z) * G i = ∑ y, A' y * B' y z) :
    ∑ i, (∑ y, ∑ z, A i y * B i y z * w z) * G i = ∑ y, ∑ z, A' y * B' y z * w z := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← h, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ mul_right_comm _ _ _

/-- The same contraction, with the vector `w` on the left. -/
private theorem sum_mul_contract_left {I Y' Z : Type*} [Fintype I] [Fintype Y'] [Fintype Z]
    {Y : I → Type*} [∀ i, Fintype (Y i)] {A B : ∀ i, Z → Y i → ℂ} {G : I → ℂ}
    {A' B' : Z → Y' → ℂ} (w : Z → ℂ)
    (h : ∀ z, ∑ i, (∑ y, A i z y * B i z y) * G i = ∑ y, A' z y * B' z y) :
    ∑ i, (∑ z, ∑ y, w z * A i z y * B i z y) * G i = ∑ z, ∑ y, w z * A' z y * B' z y := by
  simp_rw [mul_assoc (w _), ← Finset.mul_sum, ← h, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

/-- Multiplying by a reindexed block-diagonal matrix, whose blocks act on the first of two
multiplicity labels, sums over that label alone. -/
private theorem mul_blockDiagonal_kronecker_one_apply {X P Q Z K : Type*} {I J N : K → Type*}
    [Fintype P] [Fintype Z] [DecidableEq Z] [Finite K] [DecidableEq K] [∀ k, Fintype (I k)]
    [∀ k, Finite (N k)] [∀ k, DecidableEq (N k)] (A : Matrix X (P × Z) ℂ)
    (e₁ : P ≃ (k : K) × (I k × N k)) (e₂ : Q ≃ (k : K) × (J k × N k))
    (G : ∀ k, Matrix (I k) (J k) ℂ) (x : X) (k : K) (j : J k) (n : N k) (z : Z) :
    (A * (((Matrix.blockDiagonal' fun k ↦ G k ⊗ₖ (1 : Matrix (N k) (N k) ℂ)).submatrix e₁ e₂) ⊗ₖ
      (1 : Matrix Z Z ℂ))) x (e₂.symm ⟨k, (j, n)⟩, z) =
      ∑ i, A x (e₁.symm ⟨k, (i, n)⟩, z) * G k i j := by
  let _ := Fintype.ofFinite K
  let _ (k : K) := Fintype.ofFinite (N k)
  rw [Matrix.mul_apply, Fintype.sum_prod_type, ← e₁.symm.sum_comp, Fintype.sum_sigma,
    Finset.sum_eq_single k, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single n, Finset.sum_eq_single z]
    · rw [kroneckerMap_apply, submatrix_apply, e₁.apply_symm_apply, e₂.apply_symm_apply,
        Matrix.blockDiagonal'_apply_eq, kroneckerMap_apply, Matrix.one_apply_eq,
        Matrix.one_apply_eq, mul_one, mul_one]
    · intro z' _ hz
      rw [kroneckerMap_apply, Matrix.one_apply_ne hz, mul_zero, mul_zero]
    · exact absurd (Finset.mem_univ _)
    · intro n' _ hn
      refine Finset.sum_eq_zero fun z' _ ↦ ?_
      rw [kroneckerMap_apply, submatrix_apply, e₁.apply_symm_apply, e₂.apply_symm_apply,
        Matrix.blockDiagonal'_apply_eq, kroneckerMap_apply, Matrix.one_apply_ne hn, mul_zero,
        zero_mul, mul_zero]
    · exact absurd (Finset.mem_univ _)
  · intro k' _ hk
    refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun z' _ ↦ ?_
    rw [kroneckerMap_apply, submatrix_apply, e₁.apply_symm_apply, e₂.apply_symm_apply,
      Matrix.blockDiagonal'_apply_ne _ _ _ hk, zero_mul, mul_zero]
  · exact absurd (Finset.mem_univ _)

/-- Multiplying a reindexed block-diagonal matrix, whose blocks act on the first of two multiplicity
labels, by a matrix on the right sums over that label alone. -/
private theorem blockDiagonal_kronecker_one_mul_apply {P Q Y K : Type*} {I J N : K → Type*}
    [Fintype Q] [Finite K] [DecidableEq K] [∀ k, Fintype (J k)]
    [∀ k, Finite (N k)] [∀ k, DecidableEq (N k)]
    (e₁ : P ≃ (k : K) × (I k × N k)) (e₂ : Q ≃ (k : K) × (J k × N k))
    (G : ∀ k, Matrix (I k) (J k) ℂ) (B : Matrix Q Y ℂ) (k : K) (i : I k) (n : N k) (y : Y) :
    ((Matrix.blockDiagonal' fun k ↦ G k ⊗ₖ (1 : Matrix (N k) (N k) ℂ)).submatrix e₁ e₂ * B)
        (e₁.symm ⟨k, (i, n)⟩) y = ∑ j, G k i j * B (e₂.symm ⟨k, (j, n)⟩) y := by
  let _ := Fintype.ofFinite K
  let _ (k : K) := Fintype.ofFinite (N k)
  rw [Matrix.mul_apply, ← e₂.symm.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single k,
    Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single n]
    · rw [submatrix_apply, e₁.apply_symm_apply, e₂.apply_symm_apply,
        Matrix.blockDiagonal'_apply_eq, kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
    · intro n' _ hn
      rw [submatrix_apply, e₁.apply_symm_apply, e₂.apply_symm_apply,
        Matrix.blockDiagonal'_apply_eq, kroneckerMap_apply, Matrix.one_apply_ne hn.symm, mul_zero,
        zero_mul]
    · exact absurd (Finset.mem_univ _)
  · intro k' _ hk
    refine Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [submatrix_apply, e₁.apply_symm_apply, e₂.apply_symm_apply,
      Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm, zero_mul]
  · exact absurd (Finset.mem_univ _)

/-- The same statement with the blocks acting on the second of the two multiplicity labels. -/
private theorem mul_blockDiagonal_one_kronecker_apply {X P Q Z K : Type*} {I J N : K → Type*}
    [Fintype P] [Fintype Z] [DecidableEq Z] [Finite K] [DecidableEq K] [∀ k, Fintype (I k)]
    [∀ k, Finite (N k)] [∀ k, DecidableEq (N k)] (A : Matrix X (P × Z) ℂ)
    (e₁ : P ≃ (k : K) × (N k × I k)) (e₂ : Q ≃ (k : K) × (N k × J k))
    (G : ∀ k, Matrix (I k) (J k) ℂ) (x : X) (k : K) (j : J k) (n : N k) (z : Z) :
    (A * (((Matrix.blockDiagonal' fun k ↦ (1 : Matrix (N k) (N k) ℂ) ⊗ₖ G k).submatrix e₁ e₂) ⊗ₖ
      (1 : Matrix Z Z ℂ))) x (e₂.symm ⟨k, (n, j)⟩, z) =
      ∑ i, A x (e₁.symm ⟨k, (n, i)⟩, z) * G k i j := by
  have hM : (Matrix.blockDiagonal' fun k ↦ (1 : Matrix (N k) (N k) ℂ) ⊗ₖ G k).submatrix e₁ e₂ =
      (Matrix.blockDiagonal' fun k ↦ G k ⊗ₖ (1 : Matrix (N k) (N k) ℂ)).submatrix
        (e₁.trans (Equiv.sigmaCongrRight fun _ ↦ Equiv.prodComm _ _))
        (e₂.trans (Equiv.sigmaCongrRight fun _ ↦ Equiv.prodComm _ _)) := by
    ext p q
    rw [submatrix_apply, submatrix_apply, Equiv.trans_apply, Equiv.trans_apply]
    rcases e₁ p with ⟨k₁, n₁, i₁⟩
    rcases e₂ q with ⟨k₂, n₂, j₂⟩
    change _ = Matrix.blockDiagonal' (fun k ↦ G k ⊗ₖ (1 : Matrix (N k) (N k) ℂ))
      ⟨k₁, i₁, n₁⟩ ⟨k₂, j₂, n₂⟩
    by_cases hk : k₁ = k₂
    · subst hk
      rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq, kroneckerMap_apply,
        kroneckerMap_apply, mul_comm]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk, Matrix.blockDiagonal'_apply_ne _ _ _ hk]
  rw [hM]
  exact mul_blockDiagonal_kronecker_one_apply A _
    (e₂.trans (Equiv.sigmaCongrRight fun _ ↦ Equiv.prodComm _ _)) G x k j n z

/-- The first edge of the three-edge path is the printed F-move on the first
three tensor factors, with the last fusion multiplicity and final bond
coordinate unchanged.

Source: arXiv:1511.08090, equations `Fmove` and `pentagoneq`, lines 248--251
and 279--283. -/
theorem leftInnerFourfoldSynthesis_mul_leftAssocToLeftInnerPrintedFMatrix
    (a b c d e : Λ) :
    Fus.leftInnerFourfoldSynthesis a b c d e *
        (Fus.leftAssocToLeftInnerPrintedFMatrix a b c d e ⊗ₖ
          (1 : Matrix (Fin (Fus.bondDim e)) (Fin (Fus.bondDim e)) ℂ)) =
      Fus.leftAssocFourfoldSynthesis a b c d e := by
  classical
  funext x y
  rcases x with ⟨⟨⟨xa, xb⟩, xc⟩, xd⟩
  rcases y with ⟨⟨f, g, mu, nu, rho⟩, z⟩
  exact (mul_blockDiagonal_kronecker_one_apply _ _ (Fus.leftPathFirstSourceEquiv a b c d e)
    (fun g ↦ Fus.printedFMatrix a b c g) _ g ⟨f, mu, nu⟩ rho z).trans
      (sum_mul_contract_right (fun yg ↦ Fus.fusionTensor g d e rho (yg, xd) z)
        (Fus.rightTripleSynthesis_mul_printedFMatrix_entry a b c g f xa xb xc mu nu))

/-- The second edge of the three-edge path is the printed F-move on the
subtree with incoming labels `a`, `h`, and `d`.

Source: arXiv:1511.08090, equations `Fmove` and `pentagoneq`, lines 248--251
and 279--283. -/
theorem middleFourfoldSynthesis_mul_leftInnerToMiddlePrintedFMatrix
    (a b c d e : Λ) :
    Fus.middleFourfoldSynthesis a b c d e *
        (Fus.leftInnerToMiddlePrintedFMatrix a b c d e ⊗ₖ
          (1 : Matrix (Fin (Fus.bondDim e)) (Fin (Fus.bondDim e)) ℂ)) =
      Fus.leftInnerFourfoldSynthesis a b c d e := by
  classical
  funext x y
  rcases x with ⟨⟨⟨xa, xb⟩, xc⟩, xd⟩
  rcases y with ⟨⟨h, g, sigma, lambda, rho⟩, z⟩
  exact (mul_blockDiagonal_one_kronecker_apply _ _ (Fus.leftPathSecondSourceEquiv a b c d e)
    (fun h ↦ Fus.printedFMatrix a h d e) _ h ⟨g, lambda, rho⟩ sigma z).trans
      (sum_mul_contract_left (fun yh ↦ Fus.fusionTensor b c h sigma (xb, xc) yh) fun yh ↦
        Fus.rightTripleSynthesis_mul_printedFMatrix_entry a h d e g xa yh xd lambda rho z)

/-- The third edge of the three-edge path is the printed F-move on the
subtree with incoming labels `b`, `c`, and `d`.

Source: arXiv:1511.08090, equations `Fmove` and `pentagoneq`, lines 248--251
and 279--283. -/
theorem rightAssocFourfoldSynthesis_mul_middleToRightAssocPrintedFMatrix
    (a b c d e : Λ) :
    Fus.rightAssocFourfoldSynthesis a b c d e *
        (Fus.middleToRightAssocPrintedFMatrix a b c d e ⊗ₖ
          (1 : Matrix (Fin (Fus.bondDim e)) (Fin (Fus.bondDim e)) ℂ)) =
      Fus.middleFourfoldSynthesis a b c d e := by
  classical
  funext x y
  rcases x with ⟨⟨⟨xa, xb⟩, xc⟩, xd⟩
  rcases y with ⟨⟨h, i, sigma, omega, kappa⟩, z⟩
  exact (mul_blockDiagonal_kronecker_one_apply _ _ (Fus.leftPathThirdSourceEquiv a b c d e)
    (fun i ↦ Fus.printedFMatrix b c d i) _ i ⟨h, sigma, omega⟩ kappa z).trans
      (sum_mul_contract_right (fun yi ↦ Fus.fusionTensor a i e kappa (xa, yi) z)
        (Fus.rightTripleSynthesis_mul_printedFMatrix_entry b c d i h xb xc xd sigma omega))

/-- The first edge of the two-edge path is the printed F-move on the
subtree with incoming labels `f`, `c`, and `d`.

Source: arXiv:1511.08090, equations `Fmove` and `pentagoneq`, lines 248--251
and 279--283. -/
theorem pairFourfoldSynthesis_mul_leftAssocToPairPrintedFMatrix
    (a b c d e : Λ) :
    Fus.pairFourfoldSynthesis a b c d e *
        (Fus.leftAssocToPairPrintedFMatrix a b c d e ⊗ₖ
          (1 : Matrix (Fin (Fus.bondDim e)) (Fin (Fus.bondDim e)) ℂ)) =
      Fus.leftAssocFourfoldSynthesis a b c d e := by
  classical
  funext x y
  rcases x with ⟨⟨⟨xa, xb⟩, xc⟩, xd⟩
  rcases y with ⟨⟨f, g, mu, nu, rho⟩, z⟩
  exact (mul_blockDiagonal_one_kronecker_apply _ _ (Fus.rightPathFirstSourceEquiv a b c d e)
    (fun f ↦ Fus.printedFMatrix f c d e) _ f ⟨g, nu, rho⟩ mu z).trans
      (sum_mul_contract_left (fun yf ↦ Fus.fusionTensor a b f mu (xa, xb) yf) fun yf ↦
        Fus.rightTripleSynthesis_mul_printedFMatrix_entry f c d e g yf xc xd nu rho z)

/-- The second edge of the two-edge path is the printed F-move on the
subtree with incoming labels `a`, `b`, and `j`.

Source: arXiv:1511.08090, equations `Fmove` and `pentagoneq`, lines 248--251
and 279--283. -/
theorem rightAssocFourfoldSynthesis_mul_pairToRightAssocPrintedFMatrix
    (a b c d e : Λ) :
    Fus.rightAssocFourfoldSynthesis a b c d e *
        (Fus.pairToRightAssocPrintedFMatrix a b c d e ⊗ₖ
          (1 : Matrix (Fin (Fus.bondDim e)) (Fin (Fus.bondDim e)) ℂ)) =
      Fus.pairFourfoldSynthesis a b c d e := by
  classical
  funext x y
  rcases x with ⟨⟨⟨xa, xb⟩, xc⟩, xd⟩
  rcases y with ⟨⟨f, j, mu, gamma, tau⟩, z⟩
  refine ((mul_blockDiagonal_kronecker_one_apply _ _ (Fus.rightPathSecondSourceEquiv a b c d e)
    (fun j ↦ Fus.printedFMatrix a b j e) _ j ⟨f, mu, tau⟩ gamma z).trans
      (sum_mul_contract_left (fun yj ↦ Fus.fusionTensor c d j gamma (xc, xd) yj) fun yj ↦
        Fus.rightTripleSynthesis_mul_printedFMatrix_entry a b j e f xa xb yj mu tau z)).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr₂ fun yf _ yj _ ↦ congrArg (· * _) (mul_comm _ _)

/-- The three-edge path carries the fully left-associated synthesis to the
fully right-associated synthesis.

Source: arXiv:1511.08090, equation `pentagoneq`, lines 279--283. -/
theorem rightAssocFourfoldSynthesis_mul_threeEdgePrintedFMatrix
    (a b c d e : Λ) :
    Fus.rightAssocFourfoldSynthesis a b c d e *
        (Fus.threeEdgePrintedFMatrix a b c d e ⊗ₖ
          (1 : Matrix (Fin (Fus.bondDim e)) (Fin (Fus.bondDim e)) ℂ)) =
      Fus.leftAssocFourfoldSynthesis a b c d e := by
  rw [threeEdgePrintedFMatrix, mul_kronecker_one, mul_kronecker_one,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Fus.rightAssocFourfoldSynthesis_mul_middleToRightAssocPrintedFMatrix,
    Fus.middleFourfoldSynthesis_mul_leftInnerToMiddlePrintedFMatrix]
  exact Fus.leftInnerFourfoldSynthesis_mul_leftAssocToLeftInnerPrintedFMatrix
    a b c d e

/-- The two-edge path carries the fully left-associated synthesis to the
fully right-associated synthesis.

Source: arXiv:1511.08090, equation `pentagoneq`, lines 279--283. -/
theorem rightAssocFourfoldSynthesis_mul_twoEdgePrintedFMatrix
    (a b c d e : Λ) :
    Fus.rightAssocFourfoldSynthesis a b c d e *
        (Fus.twoEdgePrintedFMatrix a b c d e ⊗ₖ
          (1 : Matrix (Fin (Fus.bondDim e)) (Fin (Fus.bondDim e)) ℂ)) =
      Fus.leftAssocFourfoldSynthesis a b c d e := by
  rw [twoEdgePrintedFMatrix, mul_kronecker_one, ← Matrix.mul_assoc,
    Fus.rightAssocFourfoldSynthesis_mul_pairToRightAssocPrintedFMatrix]
  exact Fus.pairFourfoldSynthesis_mul_leftAssocToPairPrintedFMatrix
    a b c d e

/-- The two forward printed-`F` composites around the fourfold associahedron
are equal.

The proof compares their expansions into the terminal right-associated
fourfold fusion map and cancels with its explicit analysis map.  Thus the
pentagon follows from fusion-tensor biorthogonality and the elementary
three-block `F`-move, rather than from an assumed categorical pentagon.

Source: arXiv:1511.08090, equation `pentagoneq`, lines 279--283, in the
forward orientation fixed by equation `Fmove`, lines 248--251. -/
theorem threeEdgePrintedFMatrix_eq_twoEdgePrintedFMatrix
    (a b c d e : Λ) :
    Fus.threeEdgePrintedFMatrix a b c d e =
      Fus.twoEdgePrintedFMatrix a b c d e := by
  let I : Matrix (Fin (Fus.bondDim e)) (Fin (Fus.bondDim e)) ℂ := 1
  have hLift :
      Fus.threeEdgePrintedFMatrix a b c d e ⊗ₖ I =
        Fus.twoEdgePrintedFMatrix a b c d e ⊗ₖ I := by
    calc
      Fus.threeEdgePrintedFMatrix a b c d e ⊗ₖ I =
          (Fus.rightAssocFourfoldAnalysis a b c d e *
              Fus.rightAssocFourfoldSynthesis a b c d e) *
            (Fus.threeEdgePrintedFMatrix a b c d e ⊗ₖ I) := by
              rw [Fus.rightAssocFourfoldAnalysis_mul_synthesis, Matrix.one_mul]
      _ = Fus.rightAssocFourfoldAnalysis a b c d e *
            (Fus.rightAssocFourfoldSynthesis a b c d e *
              (Fus.threeEdgePrintedFMatrix a b c d e ⊗ₖ I)) := by
                rw [Matrix.mul_assoc]
      _ = Fus.rightAssocFourfoldAnalysis a b c d e *
            Fus.leftAssocFourfoldSynthesis a b c d e := by
              rw [Fus.rightAssocFourfoldSynthesis_mul_threeEdgePrintedFMatrix]
      _ = Fus.rightAssocFourfoldAnalysis a b c d e *
            (Fus.rightAssocFourfoldSynthesis a b c d e *
              (Fus.twoEdgePrintedFMatrix a b c d e ⊗ₖ I)) := by
                rw [Fus.rightAssocFourfoldSynthesis_mul_twoEdgePrintedFMatrix]
      _ = (Fus.rightAssocFourfoldAnalysis a b c d e *
              Fus.rightAssocFourfoldSynthesis a b c d e) *
            (Fus.twoEdgePrintedFMatrix a b c d e ⊗ₖ I) := by
              rw [Matrix.mul_assoc]
      _ = Fus.twoEdgePrintedFMatrix a b c d e ⊗ₖ I := by
            rw [Fus.rightAssocFourfoldAnalysis_mul_synthesis, Matrix.one_mul]
  apply Matrix.kronecker_one_injective (Fus.bondDim_pos e)
  simpa only [I] using hLift

/-- The inverse-orientation composites around the fourfold associahedron
are equal.  This is the matrix orientation printed in equation
`pentagoneq` of the source.

Source: arXiv:1511.08090, equation `pentagoneq`, lines 279--283. -/
theorem threeEdgeInversePrintedFMatrix_eq_twoEdgeInversePrintedFMatrix
    (a b c d e : Λ) :
    Fus.threeEdgeInversePrintedFMatrix a b c d e =
      Fus.twoEdgeInversePrintedFMatrix a b c d e := by
  have hThreeLeft :
      Fus.threeEdgeInversePrintedFMatrix a b c d e *
        Fus.threeEdgePrintedFMatrix a b c d e = 1 := by
    calc
      Fus.threeEdgeInversePrintedFMatrix a b c d e *
          Fus.threeEdgePrintedFMatrix a b c d e =
        Fus.leftInnerToLeftAssocInversePrintedFMatrix a b c d e *
          (Fus.middleToLeftInnerInversePrintedFMatrix a b c d e *
            ((Fus.rightAssocToMiddleInversePrintedFMatrix a b c d e *
                Fus.middleToRightAssocPrintedFMatrix a b c d e) *
              Fus.leftInnerToMiddlePrintedFMatrix a b c d e) *
            Fus.leftAssocToLeftInnerPrintedFMatrix a b c d e) := by
              simp only [threeEdgeInversePrintedFMatrix,
                threeEdgePrintedFMatrix, Matrix.mul_assoc]
      _ = Fus.leftInnerToLeftAssocInversePrintedFMatrix a b c d e *
          (Fus.middleToLeftInnerInversePrintedFMatrix a b c d e *
            Fus.leftInnerToMiddlePrintedFMatrix a b c d e) *
          Fus.leftAssocToLeftInnerPrintedFMatrix a b c d e := by
            rw [Fus.rightAssocToMiddleInverse_mul_middleToRightAssoc,
              Matrix.one_mul]
            simp only [Matrix.mul_assoc]
      _ = Fus.leftInnerToLeftAssocInversePrintedFMatrix a b c d e *
          Fus.leftAssocToLeftInnerPrintedFMatrix a b c d e := by
            rw [Fus.middleToLeftInnerInverse_mul_leftInnerToMiddle,
              Matrix.mul_one]
      _ = 1 := Fus.leftInnerToLeftAssocInverse_mul_leftAssocToLeftInner
        a b c d e
  have hTwoRight :
      Fus.twoEdgePrintedFMatrix a b c d e *
        Fus.twoEdgeInversePrintedFMatrix a b c d e = 1 := by
    calc
      Fus.twoEdgePrintedFMatrix a b c d e *
          Fus.twoEdgeInversePrintedFMatrix a b c d e =
        Fus.pairToRightAssocPrintedFMatrix a b c d e *
          ((Fus.leftAssocToPairPrintedFMatrix a b c d e *
              Fus.pairToLeftAssocInversePrintedFMatrix a b c d e) *
            Fus.rightAssocToPairInversePrintedFMatrix a b c d e) := by
              simp only [twoEdgePrintedFMatrix,
                twoEdgeInversePrintedFMatrix, Matrix.mul_assoc]
      _ = Fus.pairToRightAssocPrintedFMatrix a b c d e *
          Fus.rightAssocToPairInversePrintedFMatrix a b c d e := by
            rw [Fus.leftAssocToPair_mul_pairToLeftAssocInverse,
              Matrix.one_mul]
      _ = 1 := Fus.pairToRightAssoc_mul_rightAssocToPairInverse
        a b c d e
  have hThreeRight :
      Fus.threeEdgePrintedFMatrix a b c d e *
        Fus.twoEdgeInversePrintedFMatrix a b c d e = 1 := by
    rw [Fus.threeEdgePrintedFMatrix_eq_twoEdgePrintedFMatrix]
    exact hTwoRight
  exact rectangular_inverse_unique _ _ _ hThreeLeft hThreeRight

/-- An entry of a product of two reindexed block-diagonal matrices.  The blocks of the first factor
act on the second of its two multiplicity labels, those of the second factor on the first one.  If
`f w` runs through the intermediate indices compatible with the labels fixed by both factors, only
these indices contribute. -/
private theorem blockDiagonal_mul_blockDiagonal_apply {P Q R K K' W : Type*} {I J N : K → Type*}
    {I' J' N' : K' → Type*} [Fintype Q] [Fintype W] [DecidableEq K] [DecidableEq K']
    [∀ k, DecidableEq (N k)] [∀ k, DecidableEq (N' k)]
    (e₁ : P ≃ (k : K) × (N k × I k)) (e₂ : Q ≃ (k : K) × (N k × J k))
    (e₁' : Q ≃ (k : K') × (I' k × N' k)) (e₂' : R ≃ (k : K') × (J' k × N' k))
    (G : ∀ k, Matrix (I k) (J k) ℂ) (G' : ∀ k, Matrix (I' k) (J' k) ℂ)
    (k : K) (n : N k) (i : I k) (k' : K') (j : J' k') (n' : N' k')
    (f : W → Q) (g : W → J k) (g' : W → I' k') (hf : Function.Injective f)
    (h₁ : ∀ w, e₂ (f w) = ⟨k, (n, g w)⟩) (h₂ : ∀ w, e₁' (f w) = ⟨k', (g' w, n')⟩)
    (hrange : ∀ q, (∃ j, e₂ q = ⟨k, (n, j)⟩) → (∃ i, e₁' q = ⟨k', (i, n')⟩) → q ∈ Set.range f) :
    ((Matrix.blockDiagonal' fun k ↦ (1 : Matrix (N k) (N k) ℂ) ⊗ₖ G k).submatrix e₁ e₂ *
        (Matrix.blockDiagonal' fun k ↦ G' k ⊗ₖ (1 : Matrix (N' k) (N' k) ℂ)).submatrix e₁' e₂')
          (e₁.symm ⟨k, (n, i)⟩) (e₂'.symm ⟨k', (j, n')⟩) = ∑ w, G k i (g w) * G' k' (g' w) j := by
  rw [Matrix.mul_apply]
  refine (Fintype.sum_of_injective f hf _ _ (fun q hq ↦ ?_) fun w ↦ ?_).symm
  · by_contra h0
    rw [submatrix_apply, submatrix_apply, e₁.apply_symm_apply, e₂'.apply_symm_apply] at h0
    refine hq (hrange q ?_ ?_)
    · have h := left_ne_zero_of_mul h0
      rcases he : e₂ q with ⟨l, m, j'⟩
      rw [he] at h
      obtain rfl : k = l := by_contra fun hk ↦ h (Matrix.blockDiagonal'_apply_ne _ _ _ hk)
      rw [Matrix.blockDiagonal'_apply_eq, kroneckerMap_apply] at h
      obtain rfl : n = m := by_contra fun hn ↦ h (by rw [Matrix.one_apply_ne hn, zero_mul])
      exact ⟨j', rfl⟩
    · have h := right_ne_zero_of_mul h0
      rcases he : e₁' q with ⟨l, i', m⟩
      rw [he] at h
      obtain rfl : l = k' := by_contra fun hk ↦ h (Matrix.blockDiagonal'_apply_ne _ _ _ hk)
      rw [Matrix.blockDiagonal'_apply_eq, kroneckerMap_apply] at h
      obtain rfl : m = n' := by_contra fun hn ↦ h (by rw [Matrix.one_apply_ne hn, mul_zero])
      exact ⟨i', rfl⟩
  · rw [submatrix_apply, submatrix_apply, e₁.apply_symm_apply, e₂'.apply_symm_apply, h₁, h₂,
      Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq, kroneckerMap_apply,
      kroneckerMap_apply, Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul, mul_one]

/-- The literal indexed pentagon equation for the inverse-orientation
`F`-matrix entries.

The upper and lower multiplicity indices follow equation `pentagoneq` of
the source.  They are opposite to the forward matrix orientation fixed by
equation `Fmove`.

Source: arXiv:1511.08090, equation `pentagoneq`, lines 279--283. -/
theorem inversePrintedFMatrix_pentagon
    (a b c d e f g j i : Λ)
    (mu : Fin (Fus.fusionMultiplicity a b f))
    (nu : Fin (Fus.fusionMultiplicity f c g))
    (rho : Fin (Fus.fusionMultiplicity g d e))
    (gamma : Fin (Fus.fusionMultiplicity c d j))
    (delta : Fin (Fus.fusionMultiplicity b j i))
    (kappa : Fin (Fus.fusionMultiplicity a i e)) :
    (∑ h : Λ, ∑ sigma : Fin (Fus.fusionMultiplicity b c h),
      ∑ lambda : Fin (Fus.fusionMultiplicity a h g),
      ∑ omega : Fin (Fus.fusionMultiplicity h d i),
        Fus.inversePrintedFMatrix a b c g ⟨f, mu, nu⟩
            ⟨h, sigma, lambda⟩ *
          Fus.inversePrintedFMatrix a h d e ⟨g, lambda, rho⟩
            ⟨i, omega, kappa⟩ *
          Fus.inversePrintedFMatrix b c d i ⟨h, sigma, omega⟩
            ⟨j, gamma, delta⟩) =
      ∑ tau : Fin (Fus.fusionMultiplicity f j e),
        Fus.inversePrintedFMatrix f c d e ⟨g, nu, rho⟩
            ⟨j, gamma, tau⟩ *
          Fus.inversePrintedFMatrix a b j e ⟨f, mu, tau⟩
            ⟨i, delta, kappa⟩ := by
  have h := congrArg
    (fun M => M ⟨f, g, mu, nu, rho⟩ ⟨j, i, gamma, delta, kappa⟩)
    (Fus.threeEdgeInversePrintedFMatrix_eq_twoEdgeInversePrintedFMatrix
      a b c d e)
  have hThree := blockDiagonal_kronecker_one_mul_apply (Fus.leftPathFirstSourceEquiv a b c d e)
    (Fus.leftPathFirstTargetEquiv a b c d e) (fun g ↦ Fus.inversePrintedFMatrix a b c g)
    (Fus.middleToLeftInnerInversePrintedFMatrix a b c d e *
      Fus.rightAssocToMiddleInversePrintedFMatrix a b c d e) g ⟨f, mu, nu⟩ rho
    ⟨j, i, gamma, delta, kappa⟩
  refine Eq.trans ?_ (hThree.symm.trans (h.trans ?_))
  · simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr₂ fun sigma _ lambda _ ↦ ?_
    refine Eq.trans ?_ (congrArg _ (blockDiagonal_mul_blockDiagonal_apply
      (Fus.leftPathSecondSourceEquiv a b c d e) (Fus.leftPathSecondTargetEquiv a b c d e)
      (Fus.leftPathThirdSourceEquiv a b c d e) (Fus.leftPathThirdTargetEquiv a b c d e)
      (fun h ↦ Fus.inversePrintedFMatrix a h d e) (fun i ↦ Fus.inversePrintedFMatrix b c d i)
      h sigma ⟨g, lambda, rho⟩ i ⟨j, gamma, delta⟩ kappa
      (fun omega ↦ ⟨h, i, sigma, omega, kappa⟩) (fun omega ↦ ⟨i, omega, kappa⟩)
      (fun omega ↦ ⟨h, sigma, omega⟩) (fun _ _ hw ↦ by cases hw; rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      ?_)).symm
    · simp only [Finset.mul_sum, mul_assoc]
    · rintro ⟨h', i', sigma', omega, kappa'⟩ ⟨_, h₁⟩ ⟨_, h₂⟩
      cases h₁
      cases h₂
      exact ⟨omega, rfl⟩
  · refine blockDiagonal_mul_blockDiagonal_apply
      (Fus.rightPathFirstSourceEquiv a b c d e) (Fus.rightPathFirstTargetEquiv a b c d e)
      (Fus.rightPathSecondSourceEquiv a b c d e) (Fus.rightPathSecondTargetEquiv a b c d e)
      (fun f ↦ Fus.inversePrintedFMatrix f c d e) (fun j ↦ Fus.inversePrintedFMatrix a b j e)
      f mu ⟨g, nu, rho⟩ j ⟨i, delta, kappa⟩ gamma
      (fun tau ↦ ⟨f, j, mu, gamma, tau⟩) (fun tau ↦ ⟨j, gamma, tau⟩)
      (fun tau ↦ ⟨f, mu, tau⟩) (fun _ _ hw ↦ by cases hw; rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
    rintro ⟨f', j', mu', gamma', tau⟩ ⟨_, h₁⟩ ⟨_, h₂⟩
    cases h₁
    cases h₂
    exact ⟨tau, rfl⟩

end MPOTensor.CompleteZipperFusionFamily
