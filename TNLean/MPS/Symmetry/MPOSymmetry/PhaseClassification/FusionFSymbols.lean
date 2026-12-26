/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Fusion.BoundaryFusionFMatrix
public import TNLean.MPS.CanonicalForm.BNT.Separation
import TNLean.MPS.Symmetry.MPOSymmetry.Action.BoundaryZipperBlocked

/-!
# Fusion `F`-symbols and synthesis `F`-move

Defines the ambient fusion `F`-symbol family `FusionFSymbols` and the fusion synthesis `F`-move
predicate `SatisfiesFusionSynthesisFMove` shared across single-block and multi-block coupled
pentagon developments, and proves `satisfiesFusionSynthesisFMove_of_isNormal_separated` for
normal, positive-bond, pairwise gauge-phase-inequivalent MPO blocks.

**Local fix (multiplicity indices):** The synthesis `F`-move uses the typed `F`-matrix orientation
with left-tree rows `(v, η, χ')` and right-tree columns `(f, μ, ν)`, matching
`MPOTensor.fusionFMatrix` and correcting the reversed index pairs in GLM23. See
`docs/paper-gaps/glm23_multiplicity_l_indices.tex`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §3 (`Fsymbolsdef`);
arXiv:1511.08090, `Fmove` (lines 248–277).
-/

@[expose] public section

noncomputable section

open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix Kronecker

namespace MPSTensor.MPOSymmetry

section FusionFSymbolDefs

/-- Ambient space of fusion `F`-symbol families for fusion multiplicities `Nf` in the GLM23
analysis-oriented convention (`FusionLeftMultiplicity` rows, `FusionRightMultiplicity` columns).
Source: GLM23, `arXiv:2203.12563v3`, `Fsymbolsdef`. -/
abbrev FusionFSymbols {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ) :=
  ∀ a b c e : Fin r,
    Matrix (FusionLeftMultiplicity Nf a b c e) (FusionRightMultiplicity Nf a b c e) ℂ

/-- **Fusion synthesis `F`-move:** right-associated triple fusion synthesis contractions expand in
the left-associated triple fusion synthesis basis with coefficients `F`.
Source: GLM23, `arXiv:2203.12563v3`, `Fsymbolsdef`; arXiv:1511.08090, `Fmove` (lines 248–251). -/
def SatisfiesFusionSynthesisFMove {r : ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ}
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (F : FusionFSymbols Nf) : Prop :=
  ∀ (a b c e f : Fin r) (μ : Fin (Nf b c f)) (ν : Fin (Nf a f e))
    (xa : Fin (χ a)) (xb : Fin (χ b)) (xc : Fin (χ c)) (z : Fin (χ e)),
    (∑ v : Fin r, ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e),
      (∑ y : Fin (χ v),
        WF a b v η (finProdFinEquiv (xa, xb)) y *
          WF v c e χ' (finProdFinEquiv (y, xc)) z) *
        F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩) =
    ∑ y : Fin (χ f),
      WF b c f μ (finProdFinEquiv (xb, xc)) y * WF a f e ν (finProdFinEquiv (xa, y)) z

/-- Exact fusion maps for normal, positive-bond, pairwise gauge-phase-inequivalent MPO blocks
automatically satisfy `SatisfiesFusionSynthesisFMove WF (fusionFMatrix VF WF)`.
Source: GLM23, `arXiv:2203.12563v3`, `Fsymbolsdef`; arXiv:1511.08090, `Fmove` (lines 248–277). -/
theorem satisfiesFusionSynthesisFMove_of_isNormal_separated {r d : ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (hO : ∀ a, Kraus.IsNormal (O a)) (hχ : ∀ a, 0 < χ a)
    (hneO : MPSTensor.BlocksNotGaugePhaseEquiv O)
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) :
    SatisfiesFusionSynthesisFMove WF (fusionFMatrix VF WF) := by
  classical
  let Fus := CompleteZipperFusionFamily.ofBiorthogonalBlocked hO hχ hneO VF WF hF
  intro a b c e f μ ν xa xb xc z
  have hS :
      Fus.leftTripleSynthesis a b c e *
          (Fus.inversePrintedFMatrix a b c e ⊗ₖ
            (1 : Matrix (Fin (Fus.bondDim e)) (Fin (Fus.bondDim e)) ℂ)) =
        Fus.rightTripleSynthesis a b c e := by
    rw [← Fus.rightTripleSynthesis_mul_printedFMatrix a b c e,
      Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Fus.printedFMatrix_mul_inversePrintedFMatrix, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.mul_one]
  have hentry := congrArg (fun M ↦ M ((xa, xb), xc) (⟨f, μ, ν⟩, z)) hS
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at hentry
  have hFval : ∀ q : FusionLeftMultiplicity Nf a b c e,
      Fus.inversePrintedFMatrix a b c e q ⟨f, μ, ν⟩ =
        fusionFMatrix VF WF a b c e q ⟨f, μ, ν⟩ := fun q ↦ by
    rw [Fus.inversePrintedFMatrix_eq_inv_dim_mul_trace]
    rfl
  have hL :
      (∑ q : Fus.LeftTripleMultiplicity a b c e, ∑ z' : Fin (Fus.bondDim e),
        Fus.leftTripleSynthesis a b c e ((xa, xb), xc) (q, z') *
          (Fus.inversePrintedFMatrix a b c e ⊗ₖ
            (1 : Matrix (Fin (Fus.bondDim e)) (Fin (Fus.bondDim e)) ℂ))
            (q, z') (⟨f, μ, ν⟩, z)) =
      ∑ v : Fin r, ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e),
        (∑ y : Fin (χ v),
          WF a b v η (finProdFinEquiv (xa, xb)) y *
            WF v c e χ' (finProdFinEquiv (y, xc)) z) *
          fusionFMatrix VF WF a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := by
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun η _ ↦
      Finset.sum_congr rfl fun χ' _ ↦ ?_
    rw [hFval ⟨v, η, χ'⟩]; rfl
  exact hL.symm.trans hentry

/-- **The `F`-symbols of exact fusion maps are invertible.** For fixed outer labels, the matrix
from right-associated to left-associated multiplicities has a two-sided inverse.
Source: GLM23, `arXiv:2203.12563v3`, `Fsymbolsdef`; arXiv:1511.08090, `Fmove` (lines 248–277). -/
theorem exists_fusionFMatrix_inverse_of_isNormal_separated {r d : ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (hO : ∀ a, Kraus.IsNormal (O a)) (hχ : ∀ a, 0 < χ a)
    (hneO : MPSTensor.BlocksNotGaugePhaseEquiv O)
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) (a b c e : Fin r) :
    ∃ G : Matrix (FusionRightMultiplicity Nf a b c e) (FusionLeftMultiplicity Nf a b c e) ℂ,
      fusionFMatrix VF WF a b c e * G = 1 ∧ G * fusionFMatrix VF WF a b c e = 1 := by
  let Fus := CompleteZipperFusionFamily.ofBiorthogonalBlocked hO hχ hneO VF WF hF
  have hval : Fus.inversePrintedFMatrix a b c e = fusionFMatrix VF WF a b c e := by
    ext q p
    rw [Fus.inversePrintedFMatrix_eq_inv_dim_mul_trace]
    rfl
  exact ⟨Fus.printedFMatrix a b c e,
    hval ▸ Fus.inversePrintedFMatrix_mul_printedFMatrix a b c e,
    hval ▸ Fus.printedFMatrix_mul_inversePrintedFMatrix a b c e⟩

end FusionFSymbolDefs

end MPSTensor.MPOSymmetry
