/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Zipper.BoundaryActionLMatrix
import TNLean.MPS.Operator.BoundaryActionTreeEntries
import QICLean.Algebra.Combinatorics.FinSumPermutation
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.Operator.Boundary.BoundaryDecompositionIntertwining
import TNLean.Tactic.MatrixReciprocalSmul

/-!
# Rectangular transport between endpoint action trees

The actual L matrix carries sequential synthesis to fusion-then-action
synthesis. Together with its analysis equation, equality of the two
endpoints' raw L matrices implies equality of the cross-endpoint tree
contractions against every rectangular matrix.

The endpoint states have a common finite family of blocks, whose physical and
bond dimensions may differ between the endpoints. The fusion and action
multiplicities are common. All fusion and action maps are actual exact
biorthogonal decompositions. No inverse L matrix, common F matrix, operator
injectivity, or assumed tree-contraction equality is used.

This is the local contraction needed for the mixed endpoint operator's
cross sectors. It does not construct that operator's fusion maps or identify
gauge-class equality with equality of the chosen raw L matrices.

## References

* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, `rawrels`,
  `eq:F_symbol2`, and `1Fsymbol`, lines 491--552; mixed endpoint fusion,
  `REsubmission.tex`, lines 1667--1685.

## Cross-endpoint fusion entries

Equality of the two endpoints' actual raw L matrices yields the entrywise
fusion identity for their mixed operator. The rectangular action-tree
contraction is evaluated against a matrix unit, and its independent finite
sums are reordered into the operator-product contraction.

The case of one block, represented by `Fin 1`, is stated separately: there an
injective tensor has a positive word span, so no span is assumed.

### References

* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3,
  `REsubmission.tex`, lines 1667--1685 and 1695--1726.
-/

@[expose] public section

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

section

open scoped Matrix BigOperators Kronecker

namespace MPOTensor

section Synthesis

variable {d r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
  (VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
  (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
  (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
  (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
  {O : ∀ a, MPOTensor d (χ a)} {A : ∀ x, MPSTensor d (D x)}
  (hF : ∀ a b,
    MPSTensor.IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
  (hA : ∀ a x,
    MPSTensor.IsBiorthogonalDecomposition (actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
  (hNormal : ∀ y, Kraus.IsNormal (A y)) (hD : ∀ y, 0 < D y)

include hF hA hNormal hD in
/-- Sequential synthesis composed with the actual L matrix is
fusion-then-action synthesis. Source: GLM23 `eq:F_symbol2` and `1Fsymbol`.
The common support is derived from exact decompositions and a positive
simultaneous word span. -/
theorem actionLMatrix_synthesis (a b : Fin r) (x : Fin s)
    {L : ℕ} (hL : 0 < L) (hSpan : MPSTensor.WordTupleSpanTop A L) :
    (MPSTensor.decompositionSynthesis (sequentialActionSynthesis WA a b x)).submatrix
        id (sequentialActionCoordinateEquiv (D := D) a b x) *
      Matrix.blockDiagonal' (fun y ↦ actionLMatrix WF VA WA a b x y ⊗ₖ
        (1 : Matrix (Fin (D y)) (Fin (D y)) ℂ)) =
      (MPSTensor.decompositionSynthesis (fusionThenActionSynthesis WF WA a b x)).submatrix
        id (fusionActionCoordinateEquiv (D := D) a b x) := by
  rw [← fusionToSequentialComparison_eq_blockDiagonal VF WF VA WA hF hA hNormal hD
      a b x hSpan, Matrix.submatrix_mul_equiv]
  exact congrArg
    (fun Z ↦ Z.submatrix id (fusionActionCoordinateEquiv (D := D) (N := N) (M := M) a b x))
    (fullActionComparison_spec VF WF VA WA hF hA a b x hL hSpan).2.2.1

end Synthesis

/-- Entries of a sum of sandwiches \(\sum_i S_i X H_i\). -/
theorem sum_rectangular_sandwich_apply
    {ι α β γ δ : Type*} [Fintype ι] [Fintype β] [Fintype γ]
    (S : ι → Matrix α β ℂ) (X : Matrix β γ ℂ) (H : ι → Matrix γ δ ℂ)
    (x : α) (y : δ) :
    (∑ i, S i * X * H i) x y = ∑ i, ∑ u, ∑ v, S i x u * X u v * H i v y := by
  simp only [Matrix.sum_apply, Matrix.mul_assoc, Matrix.mul_apply,
    Finset.mul_sum, mul_assoc]

end MPOTensor

namespace MPSTensor.MPOSymmetry

section TreeMaps

variable {r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

/-- Sequential-action analysis of a path with initial block `x` and final
block `y`, with the final bond typed by `y`. -/
noncomputable abbrev blockSequentialAnalysis
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (a b : Fin r) (x y : Fin s) (p : MPOTensor.SequentialActionMultiplicity M a b x y) :
    Matrix (Fin (D y)) (Fin (χ a * χ b * D x)) ℂ :=
  MPOTensor.sequentialActionAnalysis VA a b x (MPOTensor.sequentialActionPathEquiv a b x ⟨y, p⟩)

/-- Sequential-action synthesis of a path with initial block `x` and final
block `y`. -/
noncomputable abbrev blockSequentialSynthesis
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (a b : Fin r) (x y : Fin s) (p : MPOTensor.SequentialActionMultiplicity M a b x y) :
    Matrix (Fin (χ a * χ b * D x)) (Fin (D y)) ℂ :=
  MPOTensor.sequentialActionSynthesis WA a b x (MPOTensor.sequentialActionPathEquiv a b x ⟨y, p⟩)

/-- Fusion-then-action analysis of a path with initial block `x` and final
block `y`. -/
noncomputable abbrev blockFusionThenActionAnalysis
    (VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (a b : Fin r) (x y : Fin s) (q : MPOTensor.FusionActionMultiplicity N M a b x y) :
    Matrix (Fin (D y)) (Fin (χ a * χ b * D x)) ℂ :=
  MPOTensor.fusionThenActionAnalysis VF VA a b x (MPOTensor.fusionActionPathEquiv a b x ⟨y, q⟩)

/-- Fusion-then-action synthesis of a path with initial block `x` and final
block `y`. -/
noncomputable abbrev blockFusionThenActionSynthesis
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (a b : Fin r) (x y : Fin s) (q : MPOTensor.FusionActionMultiplicity N M a b x y) :
    Matrix (Fin (χ a * χ b * D x)) (Fin (D y)) ℂ :=
  MPOTensor.fusionThenActionSynthesis WF WA a b x (MPOTensor.fusionActionPathEquiv a b x ⟨y, q⟩)

theorem blockSequentialSynthesis_apply
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (a b : Fin r) (x y z : Fin s) (i : Fin (M a z y)) (j : Fin (M b x z))
    (xa : Fin (χ a)) (xb : Fin (χ b)) (xx : Fin (D x)) (u : Fin (D y)) :
    blockSequentialSynthesis WA a b x y ⟨z, (i, j)⟩
        (finProdFinEquiv (finProdFinEquiv (xa, xb), xx)) u =
      ∑ v : Fin (D z), WA b x z j (finProdFinEquiv (xb, xx)) v *
        WA a z y i (finProdFinEquiv (xa, v)) u :=
  MPOTensor.sequentialActionSynthesis_apply WA a b x y z i j xa xb xx u

theorem blockSequentialAnalysis_apply
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (a b : Fin r) (x y z : Fin s) (i : Fin (M a z y)) (j : Fin (M b x z))
    (xa : Fin (χ a)) (xb : Fin (χ b)) (xx : Fin (D x)) (u : Fin (D y)) :
    blockSequentialAnalysis VA a b x y ⟨z, (i, j)⟩ u
        (finProdFinEquiv (finProdFinEquiv (xa, xb), xx)) =
      ∑ v : Fin (D z), VA a z y i u (finProdFinEquiv (xa, v)) *
        VA b x z j v (finProdFinEquiv (xb, xx)) :=
  MPOTensor.sequentialActionAnalysis_apply VA a b x y z i j xa xb xx u

theorem blockFusionThenActionSynthesis_apply
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (a b c : Fin r) (x y : Fin s) (k : Fin (M c x y)) (mu : Fin (N a b c))
    (xa : Fin (χ a)) (xb : Fin (χ b)) (xx : Fin (D x)) (u : Fin (D y)) :
    blockFusionThenActionSynthesis WF WA a b x y ⟨c, (k, mu)⟩
        (finProdFinEquiv (finProdFinEquiv (xa, xb), xx)) u =
      ∑ v : Fin (χ c), WF a b c mu (finProdFinEquiv (xa, xb)) v *
        WA c x y k (finProdFinEquiv (v, xx)) u :=
  MPOTensor.fusionThenActionSynthesis_apply WF WA a b c x y mu k xa xb xx u

theorem blockFusionThenActionAnalysis_apply
    (VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (a b c : Fin r) (x y : Fin s) (k : Fin (M c x y)) (mu : Fin (N a b c))
    (xa : Fin (χ a)) (xb : Fin (χ b)) (xx : Fin (D x)) (u : Fin (D y)) :
    blockFusionThenActionAnalysis VF VA a b x y ⟨c, (k, mu)⟩ u
        (finProdFinEquiv (finProdFinEquiv (xa, xb), xx)) =
      ∑ v : Fin (χ c), VA c x y k u (finProdFinEquiv (v, xx)) *
        VF a b c mu v (finProdFinEquiv (xa, xb)) :=
  MPOTensor.fusionThenActionAnalysis_apply VF VA a b c x y mu k xa xb xx u

end TreeMaps

section Relations

variable {d r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
  (VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
  (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
  (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
  (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
  {O : ∀ a, MPOTensor d (χ a)} {A : ∀ x, MPSTensor d (D x)}
  (hF : ∀ a b,
    IsBiorthogonalDecomposition (MPOTensor.mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
  (hA : ∀ a x,
    IsBiorthogonalDecomposition (MPOTensor.actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
  (hInj : ∀ y, Kraus.IsInjective (A y)) (hD : ∀ y, 0 < D y)
  {L : ℕ} (hL : 0 < L) (hSpan : WordTupleSpanTop A L)

include hF hA hInj hD hL hSpan in
/-- The two L relations of one fixed initial and final block, for injective
blocks with a positive simultaneous word span. Source: GLM23
`eq:F_symbol2` and `1Fsymbol`. -/
theorem block_actionLMatrix_relations (a b : Fin r) (x y : Fin s) :
    (∀ p : MPOTensor.SequentialActionMultiplicity M a b x y,
      ∑ q : MPOTensor.FusionActionMultiplicity N M a b x y,
        MPOTensor.actionLMatrix WF VA WA a b x y p q •
          blockFusionThenActionAnalysis VF VA a b x y q =
        blockSequentialAnalysis VA a b x y p) ∧
    (∀ q : MPOTensor.FusionActionMultiplicity N M a b x y,
      ∑ p : MPOTensor.SequentialActionMultiplicity M a b x y,
        MPOTensor.actionLMatrix WF VA WA a b x y p q •
          blockSequentialSynthesis WA a b x y p =
        blockFusionThenActionSynthesis WF WA a b x y q) := by
  constructor
  · intro p
    refine Matrix.ext fun u v => ?_
    have h := congrArg (fun Z ↦ Z ⟨y, p, u⟩ v)
      (MPOTensor.actionLMatrix_analysis VF WF VA WA
        hF hA (fun y ↦ (hInj y).isNormal) hD a b x hL hSpan)
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single y
      (fun y' _ hy' => Finset.sum_eq_zero fun w _ => by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hy'), zero_mul])
      (absurd (Finset.mem_univ _))] at h
    simp only [Matrix.blockDiagonal'_apply_eq, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Matrix.submatrix_apply,
      MPSTensor.decompositionAnalysis, MPOTensor.fusionActionCoordinateEquiv,
      MPOTensor.sequentialActionCoordinateEquiv, Equiv.coe_fn_mk, id_eq] at h
    refine Eq.trans ?_ h
    erw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    erw [Matrix.smul_apply, smul_eq_mul]
  · intro q
    refine Matrix.ext fun u v => ?_
    have h := congrArg (fun Z ↦ Z u ⟨y, q, v⟩)
      (MPOTensor.actionLMatrix_synthesis VF WF VA WA
        hF hA (fun y ↦ (hInj y).isNormal) hD a b x hL hSpan)
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single y
      (fun y' _ hy' => Finset.sum_eq_zero fun w _ => by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hy', mul_zero])
      (absurd (Finset.mem_univ _))] at h
    simp only [Matrix.blockDiagonal'_apply_eq, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.submatrix_apply,
      MPSTensor.decompositionSynthesis, MPOTensor.fusionActionCoordinateEquiv,
      MPOTensor.sequentialActionCoordinateEquiv, Equiv.coe_fn_mk, id_eq] at h
    refine Eq.trans ?_ h
    erw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    erw [Matrix.smul_apply, smul_eq_mul, mul_comm]

end Relations

section CrossEndpoint

variable {d₀ d₁ r s : ℕ} {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
  (VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
  (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
  (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
  (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
  (VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
  (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
  (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
  (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
  {O₀ : ∀ a, MPOTensor d₀ (χ₀ a)} {A₀ : ∀ x, MPSTensor d₀ (D₀ x)}
  {O₁ : ∀ a, MPOTensor d₁ (χ₁ a)} {A₁ : ∀ x, MPSTensor d₁ (D₁ x)}
  (hF₀ : ∀ a b,
    IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
  (hA₀ : ∀ a x,
    IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
  (hF₁ : ∀ a b,
    IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
  (hA₁ : ∀ a x,
    IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
  (hInj₀ : ∀ y, Kraus.IsInjective (A₀ y)) (hInj₁ : ∀ y, Kraus.IsInjective (A₁ y))
  (hD₀ : ∀ y, 0 < D₀ y) (hD₁ : ∀ y, 0 < D₁ y)
  {L₀ L₁ : ℕ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
  (hSpan₀ : WordTupleSpanTop A₀ L₀) (hSpan₁ : WordTupleSpanTop A₁ L₁)

include hF₀ hA₀ hF₁ hA₁ hInj₀ hInj₁ hD₀ hD₁ hL₀ hL₁ hSpan₀ hSpan₁ in
/-- Equal actual raw L matrices of a pair of corresponding blocks identify
the two endpoint-crossed tree contractions for every rectangular final-bond
matrix. Source: GLM23, `REsubmission.tex`, lines 1695--1726, using
`eq:F_symbol2`. -/
theorem blockCrossEndpoint_actionTree_contraction (a b : Fin r) (x y : Fin s)
    (hL : MPOTensor.actionLMatrix WF₀ VA₀ WA₀ a b x y =
      MPOTensor.actionLMatrix WF₁ VA₁ WA₁ a b x y)
    (X : Matrix (Fin (D₀ y)) (Fin (D₁ y)) ℂ) :
    (∑ p : MPOTensor.SequentialActionMultiplicity M a b x y,
      blockSequentialSynthesis WA₀ a b x y p * X * blockSequentialAnalysis VA₁ a b x y p) =
    ∑ q : MPOTensor.FusionActionMultiplicity N M a b x y,
      blockFusionThenActionSynthesis WF₀ WA₀ a b x y q * X *
        blockFusionThenActionAnalysis VF₁ VA₁ a b x y q := by
  have hS := (block_actionLMatrix_relations VF₀ WF₀ VA₀ WA₀
    hF₀ hA₀ hInj₀ hD₀ hL₀ hSpan₀ a b x y).2
  have hH := (block_actionLMatrix_relations VF₁ WF₁ VA₁ WA₁
    hF₁ hA₁ hInj₁ hD₁ hL₁ hSpan₁ a b x y).1
  calc
    _ = ∑ p : MPOTensor.SequentialActionMultiplicity M a b x y,
        blockSequentialSynthesis WA₀ a b x y p * X *
          (∑ q : MPOTensor.FusionActionMultiplicity N M a b x y,
            MPOTensor.actionLMatrix WF₁ VA₁ WA₁ a b x y p q •
              blockFusionThenActionAnalysis VF₁ VA₁ a b x y q) := by simp_rw [hH]
    _ = ∑ q : MPOTensor.FusionActionMultiplicity N M a b x y,
        (∑ p : MPOTensor.SequentialActionMultiplicity M a b x y,
          MPOTensor.actionLMatrix WF₀ VA₀ WA₀ a b x y p q •
            blockSequentialSynthesis WA₀ a b x y p) * X *
          blockFusionThenActionAnalysis VF₁ VA₁ a b x y q := by
      simp_rw [Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_mul, Matrix.smul_mul, hL]
      rw [Finset.sum_comm]
    _ = _ := by simp_rw [hS]

include hF₀ hA₀ hF₁ hA₁ hInj₀ hInj₁ hD₀ hD₁ hL₀ hL₁ hSpan₀ hSpan₁ in
/-- The block cross-endpoint contraction in physical leg coordinates.
Source: GLM23, lines 1695--1726. -/
theorem blockCrossEndpoint_actionTree_contraction_apply (a b : Fin r) (x y : Fin s)
    (hL : MPOTensor.actionLMatrix WF₀ VA₀ WA₀ a b x y =
      MPOTensor.actionLMatrix WF₁ VA₁ WA₁ a b x y)
    (X : Matrix (Fin (D₀ y)) (Fin (D₁ y)) ℂ)
    (xa₀ : Fin (χ₀ a)) (xb₀ : Fin (χ₀ b)) (x₀ : Fin (D₀ x))
    (xa₁ : Fin (χ₁ a)) (xb₁ : Fin (χ₁ b)) (x₁ : Fin (D₁ x)) :
    (∑ z : Fin s, ∑ i : Fin (M a z y), ∑ j : Fin (M b x z),
      ∑ u : Fin (D₀ y), ∑ v : Fin (D₁ y),
      (∑ t : Fin (D₀ z),
        WA₀ b x z j (finProdFinEquiv (xb₀, x₀)) t *
          WA₀ a z y i (finProdFinEquiv (xa₀, t)) u) * X u v *
      (∑ t : Fin (D₁ z),
        VA₁ a z y i v (finProdFinEquiv (xa₁, t)) *
          VA₁ b x z j t (finProdFinEquiv (xb₁, x₁)))) =
    ∑ c : Fin r, ∑ k : Fin (M c x y), ∑ mu : Fin (N a b c),
      ∑ u : Fin (D₀ y), ∑ v : Fin (D₁ y),
        (∑ t : Fin (χ₀ c),
          WF₀ a b c mu (finProdFinEquiv (xa₀, xb₀)) t *
            WA₀ c x y k (finProdFinEquiv (t, x₀)) u) * X u v *
        (∑ t : Fin (χ₁ c),
          VA₁ c x y k v (finProdFinEquiv (t, x₁)) *
            VF₁ a b c mu t (finProdFinEquiv (xa₁, xb₁))) := by
  have h := congrArg
    (fun Z ↦ Z (finProdFinEquiv (finProdFinEquiv (xa₀, xb₀), x₀))
      (finProdFinEquiv (finProdFinEquiv (xa₁, xb₁), x₁)))
    (blockCrossEndpoint_actionTree_contraction
      VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ hF₀ hA₀ hF₁ hA₁
      hInj₀ hInj₁ hD₀ hD₁ hL₀ hL₁ hSpan₀ hSpan₁ a b x y hL X)
  rw [MPOTensor.sum_rectangular_sandwich_apply, MPOTensor.sum_rectangular_sandwich_apply] at h
  simpa only [Fintype.sum_sigma, Fintype.sum_prod_type, blockSequentialSynthesis_apply,
    blockSequentialAnalysis_apply, blockFusionThenActionSynthesis_apply,
    blockFusionThenActionAnalysis_apply] using h

include hF₀ hA₀ hF₁ hA₁ hInj₀ hInj₁ hD₀ hD₁ hL₀ hL₁ hSpan₀ hSpan₁ in
/-- The cross-sector fusion identity of a pair of corresponding blocks, with
the intermediate block `z` summed. It follows by selecting one matrix unit in
the block cross-endpoint contraction. Source: GLM23, `REsubmission.tex`,
lines 1724--1726: "this can be seen as in the injective case". -/
theorem blockCrossEndpoint_fusion_entry (a b : Fin r) (x y : Fin s)
    (hL : MPOTensor.actionLMatrix WF₀ VA₀ WA₀ a b x y =
      MPOTensor.actionLMatrix WF₁ VA₁ WA₁ a b x y)
    (r₀ : Fin (D₀ y)) (k₀ : Fin (D₀ x)) (s₁ : Fin (D₁ y)) (l₁ : Fin (D₁ x))
    (α₀ : Fin (χ₀ a)) (γ₀ : Fin (χ₀ b)) (β₁ : Fin (χ₁ a)) (δ₁ : Fin (χ₁ b)) :
    (∑ z : Fin s, ∑ u : Fin (D₀ z), ∑ v : Fin (D₁ z),
      (∑ i : Fin (M a z y),
        WA₀ a z y i (finProdFinEquiv (α₀, u)) r₀ *
          VA₁ a z y i s₁ (finProdFinEquiv (β₁, v))) *
      (∑ j : Fin (M b x z),
        WA₀ b x z j (finProdFinEquiv (γ₀, k₀)) u *
          VA₁ b x z j v (finProdFinEquiv (δ₁, l₁)))) =
    ∑ c : Fin r, ∑ mu : Fin (N a b c),
      ∑ ξ : Fin (χ₀ c), ∑ η : Fin (χ₁ c),
        WF₀ a b c mu (finProdFinEquiv (α₀, γ₀)) ξ *
          (∑ h : Fin (M c x y),
            WA₀ c x y h (finProdFinEquiv (ξ, k₀)) r₀ *
              VA₁ c x y h s₁ (finProdFinEquiv (η, l₁))) *
          VF₁ a b c mu η (finProdFinEquiv (β₁, δ₁)) := by
  classical
  have h := blockCrossEndpoint_actionTree_contraction_apply
    VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ hF₀ hA₀ hF₁ hA₁
    hInj₀ hInj₁ hD₀ hD₁ hL₀ hL₁ hSpan₀ hSpan₁ a b x y hL (Matrix.single r₀ s₁ 1)
    α₀ γ₀ k₀ β₁ δ₁ l₁
  simp only [Matrix.single_apply, ite_and, mul_ite, ite_mul, mul_one, mul_zero,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_const_zero,
    Finset.mem_univ, ite_true] at h
  calc
    _ = ∑ z : Fin s, ∑ i : Fin (M a z y), ∑ j : Fin (M b x z),
        (∑ u : Fin (D₀ z),
          WA₀ b x z j (finProdFinEquiv (γ₀, k₀)) u *
            WA₀ a z y i (finProdFinEquiv (α₀, u)) r₀) *
        (∑ v : Fin (D₁ z),
          VA₁ a z y i s₁ (finProdFinEquiv (β₁, v)) *
            VA₁ b x z j v (finProdFinEquiv (δ₁, l₁))) := by
      refine Finset.sum_congr rfl fun (z : Fin s) _ ↦ ?_
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [Fintype.sum_last_two_first_four]
      refine Finset.sum_congr rfl fun (i : Fin (M a z y)) _ ↦ ?_
      refine Finset.sum_congr rfl fun (j : Fin (M b x z)) _ ↦ ?_
      refine Finset.sum_congr rfl fun (u : Fin (D₀ z)) _ ↦ ?_
      refine Finset.sum_congr rfl fun (v : Fin (D₁ z)) _ ↦ ?_
      ring
    _ = ∑ c : Fin r, ∑ k : Fin (M c x y), ∑ mu : Fin (N a b c),
        (∑ ξ : Fin (χ₀ c),
          WF₀ a b c mu (finProdFinEquiv (α₀, γ₀)) ξ *
            WA₀ c x y k (finProdFinEquiv (ξ, k₀)) r₀) *
        (∑ η : Fin (χ₁ c),
          VA₁ c x y k s₁ (finProdFinEquiv (η, l₁)) *
            VF₁ a b c mu η (finProdFinEquiv (β₁, δ₁))) := h
    _ = _ := by
      refine Finset.sum_congr rfl fun (c : Fin r) _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun (mu : Fin (N a b c)) _ ↦ ?_
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun (ξ : Fin (χ₀ c)) _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun (η : Fin (χ₁ c)) _ ↦ ?_
      refine Finset.sum_congr rfl fun (k : Fin (M c x y)) _ ↦ ?_
      ring

end CrossEndpoint

end MPSTensor.MPOSymmetry

namespace MPOTensor

section SingleState

variable {d₀ d₁ r D₀ D₁ : ℕ} {χ₀ χ₁ : Fin r → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
  (VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
  (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
  (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
  (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
  (VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
  (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
  (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
  (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
  {O₀ : ∀ a, MPOTensor d₀ (χ₀ a)} {A₀ : MPSTensor d₀ D₀}
  {O₁ : ∀ a, MPOTensor d₁ (χ₁ a)} {A₁ : MPSTensor d₁ D₁}
  (hF₀ : ∀ a b,
    MPSTensor.IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
  (hA₀ : ∀ a, MPSTensor.IsBiorthogonalDecomposition (actTensor (O₀ a) A₀)
    (fun _ : Fin (m a) ↦ A₀) (VA₀ a) (WA₀ a))
  (hF₁ : ∀ a b,
    MPSTensor.IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
  (hA₁ : ∀ a, MPSTensor.IsBiorthogonalDecomposition (actTensor (O₁ a) A₁)
    (fun _ : Fin (m a) ↦ A₁) (VA₁ a) (WA₁ a))
  (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
  (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)

include hF₀ hA₀ hF₁ hA₁ hInj₀ hInj₁ hD₀ hD₁ in
/-- The mixed cross-sector fusion identity, with both physical matrix entries
and all operator bonds explicit. It is the case of one block of
`MPSTensor.MPOSymmetry.blockCrossEndpoint_fusion_entry`. Source: GLM23, `REsubmission.tex`,
lines 1667--1685. -/
theorem crossEndpoint_fusion_entry_of_actionLMatrix_eq
    (a b : Fin r)
    (hL : actionLMatrix WF₀ (fun a (_ _ : Fin 1) ↦ VA₀ a)
        (fun a _ _ ↦ WA₀ a) a b 0 0 =
      actionLMatrix WF₁ (fun a (_ _ : Fin 1) ↦ VA₁ a)
        (fun a _ _ ↦ WA₁ a) a b 0 0)
    (r₀ k₀ : Fin D₀) (s₁ l₁ : Fin D₁)
    (α₀ : Fin (χ₀ a)) (γ₀ : Fin (χ₀ b))
    (β₁ : Fin (χ₁ a)) (δ₁ : Fin (χ₁ b)) :
    (∑ u : Fin D₀, ∑ v : Fin D₁,
      (∑ i : Fin (m a),
        WA₀ a i (finProdFinEquiv (α₀, u)) r₀ *
          VA₁ a i s₁ (finProdFinEquiv (β₁, v))) *
      (∑ j : Fin (m b),
        WA₀ b j (finProdFinEquiv (γ₀, k₀)) u *
          VA₁ b j v (finProdFinEquiv (δ₁, l₁)))) =
    ∑ c : Fin r, ∑ mu : Fin (N a b c),
      ∑ ξ : Fin (χ₀ c), ∑ η : Fin (χ₁ c),
        WF₀ a b c mu (finProdFinEquiv (α₀, γ₀)) ξ *
          (∑ h : Fin (m c),
            WA₀ c h (finProdFinEquiv (ξ, k₀)) r₀ *
              VA₁ c h s₁ (finProdFinEquiv (η, l₁))) *
          VF₁ a b c mu η (finProdFinEquiv (β₁, δ₁)) := by
  let e a := (Equiv.sigmaEquivProd (Fin 1) (Fin (m a))).trans (Equiv.uniqueProd _ _)
  obtain ⟨L₀, hL₀, hSpan₀⟩ := MPSTensor.exists_positive_wordTupleSpanTop_of_isNormal
    (A := fun _ : Fin 1 ↦ A₀) (fun _ ↦ hInj₀.isNormal) (fun _ ↦ hD₀)
    (fun y z hyz ↦ (hyz (Subsingleton.elim _ _)).elim)
  obtain ⟨L₁, hL₁, hSpan₁⟩ := MPSTensor.exists_positive_wordTupleSpanTop_of_isNormal
    (A := fun _ : Fin 1 ↦ A₁) (fun _ ↦ hInj₁.isNormal) (fun _ ↦ hD₁)
    (fun y z hyz ↦ (hyz (Subsingleton.elim _ _)).elim)
  simpa only [Fin.sum_univ_one] using MPSTensor.MPOSymmetry.blockCrossEndpoint_fusion_entry
    VF₀ WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
    VF₁ WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) hF₀
    (fun a _ ↦ (hA₀ a).reindex (e a)) hF₁
    (fun a _ ↦ (hA₁ a).reindex (e a))
    (fun _ ↦ hInj₀) (fun _ ↦ hInj₁) (fun _ ↦ hD₀) (fun _ ↦ hD₁)
    hL₀ hL₁ hSpan₀ hSpan₁ a b 0 0 hL r₀ k₀ s₁ l₁ α₀ γ₀ β₁ δ₁

end SingleState

end MPOTensor

end
