/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Fusion.BlockedBNTFusionIsometries
public import TNLean.MPS.Operator.Fusion.CompleteZipperFusionInverse
import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousLeftInverse
import QICLean.Algebra.Unitary.MatrixIsometryEntries

/-!
# Complete zipper data from blocked BNT fusion isometries

After one common positive blocking, the length-independent fusion map
`U_{α,β}` is a unitary coordinate map between the product bond space and the
direct sum of the fusion sectors.  Reindexing the product bond space as a pair,
its adjoint is the synthesis map and the map itself is the analysis map of the
complete zipper family.  The blocked zipper identities, reconstruction,
injectivity, and simultaneous block-letter inverse have already been derived
from the source BNT assumptions.

The common block length is strictly positive.

## References

* arXiv:1606.00608, BNT separation at lines 317--345, equation `Ualphabeta`
  at lines 986--993, and length independence at lines 995--1010.
* arXiv:1511.08090, fusion tensors and zipper equations at lines 161--200,
  simultaneous inverse at lines 269--277, and common blocking at lines
  427--431.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker
open Matrix

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace MPOTensor.BNTFusionIsometryFamily

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The blocked complete-zipper synthesis map, namely the adjoint of the
source fusion map with the product bond index written as a pair.

Source: arXiv:1511.08090, fusion tensor orientation at lines 161--163 and
zipper equations at lines 193--200. -/
noncomputable def blockedFusionSynthesis
    {g : ℕ} (Fam : BNTFusionIsometryFamily (Fin g) ι)
    (α β : Fin g) :
    Matrix (Fin (Fam.bondDim α) × Fin (Fam.bondDim β))
      ((γ : Fin g) ×
        (Fin (Fam.chi.dim α β γ) × Fin (Fam.bondDim γ))) ℂ :=
  fun xy z ↦ (Fam.fusionIsometry α β)ᴴ (finProdFinEquiv xy) z

/-- The blocked complete-zipper analysis map, namely the source fusion map
with the product bond index written as a pair.

Source: arXiv:1511.08090, left inverses at line 161 and the second zipper
equation at lines 198--200. -/
noncomputable def blockedFusionAnalysis
    {g : ℕ} (Fam : BNTFusionIsometryFamily (Fin g) ι)
    (α β : Fin g) :
    Matrix ((γ : Fin g) ×
        (Fin (Fam.chi.dim α β γ) × Fin (Fam.bondDim γ)))
      (Fin (Fam.bondDim α) × Fin (Fam.bondDim β)) ℂ :=
  fun z xy ↦ Fam.fusionIsometry α β z (finProdFinEquiv xy)

/-- The blocked complete-zipper analysis map is the conjugate transpose of
the blocked synthesis map.

Source: arXiv:1511.08090, lines 161--200; arXiv:1606.00608, equation
`Ualphabeta`, lines 986--993. -/
theorem blockedFusionAnalysis_eq_conjTranspose_synthesis
    {g : ℕ} (Fam : BNTFusionIsometryFamily (Fin g) ι) (α β : Fin g) :
    Fam.blockedFusionAnalysis α β = (Fam.blockedFusionSynthesis α β)ᴴ := by
  ext z xy
  simp [blockedFusionAnalysis, blockedFusionSynthesis, Matrix.conjTranspose_apply]

/-- Pair coisometry gives biorthogonality of the blocked analysis and
synthesis maps.

Source: arXiv:1511.08090, the fusion-tensor left-inverse relation at line
161. -/
theorem blockedFusionAnalysis_mul_blockedFusionSynthesis
    {g : ℕ} (Fam : BNTFusionIsometryFamily (Fin g) ι)
    (hcoisometry : ∀ α β : Fin g,
      Fam.fusionIsometry α β * (Fam.fusionIsometry α β)ᴴ = 1)
    (α β : Fin g) :
    Fam.blockedFusionAnalysis α β * Fam.blockedFusionSynthesis α β = 1 := by
  ext x y
  simp only [blockedFusionAnalysis, blockedFusionSynthesis, Matrix.mul_apply,
    Matrix.one_apply]
  have h := Matrix.sum_mul_star_eq_ite_of_mul_conjTranspose_eq_one
    (Fam.fusionIsometry α β) (hcoisometry α β) x y
  calc
    (∑ xy : Fin (Fam.bondDim α) × Fin (Fam.bondDim β),
      Fam.fusionIsometry α β x (finProdFinEquiv xy) *
        (Fam.fusionIsometry α β)ᴴ (finProdFinEquiv xy) y) =
        ∑ q : Fin (Fam.bondDim α * Fam.bondDim β),
          Fam.fusionIsometry α β x q *
            (Fam.fusionIsometry α β)ᴴ q y :=
      Equiv.sum_comp
        (finProdFinEquiv :
          (Fin (Fam.bondDim α) × Fin (Fam.bondDim β)) ≃
            Fin (Fam.bondDim α * Fam.bondDim β))
        (fun q ↦ Fam.fusionIsometry α β x q *
          (Fam.fusionIsometry α β)ᴴ q y)
    _ = if x = y then 1 else 0 := by
      simpa only [Matrix.conjTranspose_apply] using h

/-- The blocked second zipper identity in the paired product-bond
coordinates of the complete zipper family.

Source: arXiv:1511.08090, equation `zippercondition` at lines 198--200. -/
theorem blockedFusionAnalysis_mul_pairLetter
    {g L : ℕ} (Fam : BNTFusionIsometryFamily (Fin g) ι)
    (α β : Fin g) (I J : Fin L → ι)
    (hzipper : Fam.fusionIsometry α β *
          mulTensor ((Fam.tensor α).blockOp L)
            ((Fam.tensor β).blockOp L) (I, J) =
        Fam.blockedUnweightedDirectSumLetter L α β I J *
          Fam.fusionIsometry α β) :
    Fam.blockedFusionAnalysis α β *
        (∑ K : Fin L → ι,
          (Fam.tensor α).blockOp L (I, K) ⊗ₖ
            (Fam.tensor β).blockOp L (K, J)) =
      Fam.blockedUnweightedDirectSumLetter L α β I J *
        Fam.blockedFusionAnalysis α β := by
  ext x y
  have h := congrArg (fun M ↦ M x (finProdFinEquiv y)) hzipper
  simp only [blockedFusionAnalysis, Matrix.mul_apply]
  calc
    (∑ xy : Fin (Fam.bondDim α) × Fin (Fam.bondDim β),
      Fam.fusionIsometry α β x (finProdFinEquiv xy) *
        (∑ K : Fin L → ι,
          (Fam.tensor α).blockOp L (I, K) ⊗ₖ
            (Fam.tensor β).blockOp L (K, J)) xy y) =
        ∑ q : Fin (Fam.bondDim α * Fam.bondDim β),
          Fam.fusionIsometry α β x q *
            mulTensor ((Fam.tensor α).blockOp L)
              ((Fam.tensor β).blockOp L) (I, J) q
                (finProdFinEquiv y) := by
      simpa [mulTensor_apply] using
        Equiv.sum_comp
          (finProdFinEquiv :
            (Fin (Fam.bondDim α) × Fin (Fam.bondDim β)) ≃
              Fin (Fam.bondDim α * Fam.bondDim β))
          (fun q ↦ Fam.fusionIsometry α β x q *
            mulTensor ((Fam.tensor α).blockOp L)
              ((Fam.tensor β).blockOp L) (I, J) q
                (finProdFinEquiv y))
    _ = ∑ z, Fam.blockedUnweightedDirectSumLetter L α β I J x z *
          Fam.fusionIsometry α β z (finProdFinEquiv y) := by
      simpa [Matrix.mul_apply] using h

/-- The blocked first zipper identity in the paired product-bond coordinates
of the complete zipper family.

Source: arXiv:1511.08090, equation `zippercondition` at lines 193--196. -/
theorem pairLetter_mul_blockedFusionSynthesis
    {g L : ℕ} (Fam : BNTFusionIsometryFamily (Fin g) ι)
    (α β : Fin g) (I J : Fin L → ι)
    (hzipper : mulTensor ((Fam.tensor α).blockOp L)
          ((Fam.tensor β).blockOp L) (I, J) *
        (Fam.fusionIsometry α β)ᴴ =
      (Fam.fusionIsometry α β)ᴴ *
        Fam.blockedUnweightedDirectSumLetter L α β I J) :
    (∑ K : Fin L → ι,
        (Fam.tensor α).blockOp L (I, K) ⊗ₖ
          (Fam.tensor β).blockOp L (K, J)) *
        Fam.blockedFusionSynthesis α β =
      Fam.blockedFusionSynthesis α β *
        Fam.blockedUnweightedDirectSumLetter L α β I J := by
  ext x y
  have h := congrArg (fun M ↦ M (finProdFinEquiv x) y) hzipper
  simp only [blockedFusionSynthesis, Matrix.mul_apply]
  calc
    (∑ xy : Fin (Fam.bondDim α) × Fin (Fam.bondDim β),
      (∑ K : Fin L → ι,
        (Fam.tensor α).blockOp L (I, K) ⊗ₖ
          (Fam.tensor β).blockOp L (K, J)) x xy *
        (Fam.fusionIsometry α β)ᴴ (finProdFinEquiv xy) y) =
      ∑ q : Fin (Fam.bondDim α * Fam.bondDim β),
        mulTensor ((Fam.tensor α).blockOp L)
            ((Fam.tensor β).blockOp L) (I, J)
              (finProdFinEquiv x) q *
          (Fam.fusionIsometry α β)ᴴ q y := by
      simpa [mulTensor_apply] using
        Equiv.sum_comp
          (finProdFinEquiv :
            (Fin (Fam.bondDim α) × Fin (Fam.bondDim β)) ≃
              Fin (Fam.bondDim α * Fam.bondDim β))
          (fun q ↦ mulTensor ((Fam.tensor α).blockOp L)
              ((Fam.tensor β).blockOp L) (I, J)
                (finProdFinEquiv x) q *
            (Fam.fusionIsometry α β)ᴴ q y)
    _ = ∑ z, (Fam.fusionIsometry α β)ᴴ (finProdFinEquiv x) z *
          Fam.blockedUnweightedDirectSumLetter L α β I J z y := by
      simpa [Matrix.mul_apply] using h

/-- The blocked product letter is reconstructed through the fusion support in
the paired product-bond coordinates.

Source: arXiv:1511.08090, equation `inversegaugeone` at lines 181--191. -/
theorem pairLetter_eq_blockedFusionSynthesis_mul_directSum_mul_analysis
    {g L : ℕ} (Fam : BNTFusionIsometryFamily (Fin g) ι)
    (α β : Fin g) (I J : Fin L → ι)
    (hreconstruct : mulTensor ((Fam.tensor α).blockOp L)
          ((Fam.tensor β).blockOp L) (I, J) =
        (Fam.fusionIsometry α β)ᴴ *
          Fam.blockedUnweightedDirectSumLetter L α β I J *
            Fam.fusionIsometry α β) :
    (∑ K : Fin L → ι,
      (Fam.tensor α).blockOp L (I, K) ⊗ₖ
        (Fam.tensor β).blockOp L (K, J)) =
      Fam.blockedFusionSynthesis α β *
        Fam.blockedUnweightedDirectSumLetter L α β I J *
          Fam.blockedFusionAnalysis α β := by
  ext x y
  have h := congrArg
    (fun M ↦ M (finProdFinEquiv x) (finProdFinEquiv y)) hreconstruct
  simpa [blockedFusionSynthesis, blockedFusionAnalysis, mulTensor_apply,
    Matrix.mul_apply] using h

/-- Length-independent source BNT fusion isometries determine complete zipper
fusion data after one common positive blocking.

The synthesis matrix is the reindexed adjoint of `U_{α,β}`, the analysis
matrix is the reindexed `U_{α,β}`, and the fusion multiplicity is the
dimension of the corresponding chi space.  Injectivity, the simultaneous
block-letter inverse, and pair coisometry are derived from the BNT witness;
none is an additional hypothesis.

Source: arXiv:1606.00608, BNT separation at lines 317--345, equation
`Ualphabeta` at lines 986--993, and length independence at lines 995--1010;
arXiv:1511.08090, complete zipper data at lines 161--200 and simultaneous
inverse at lines 269--277. -/
theorem exists_blocked_completeZipperFusionFamily
    {g D : ℕ} (Fam : BNTFusionIsometryFamily (Fin g) ι)
    {A : MPTensor (ι × ι) (Fin D)}
    (hBNT : MPSTensor.IsBasisOfNormalTensors A
      (fun γ : Fin g ↦ ⟨Fam.bondDim γ, Fam.tensor γ⟩))
    (c : BNTLabelCoefficientFamily (Fin g))
    (hχ : c.HasPositiveLengthChiTracePowerForm Fam.chi)
    (hLI : c.LengthIndependent) :
    ∃ L : ℕ, 0 < L ∧
      ∃ Fus : CompleteZipperFusionFamily
          (Fin g) (Fin L → ι),
        Fus.bondDim = Fam.bondDim ∧
        Fus.fusionMultiplicity = Fam.chi.dim ∧
        (∀ γ, HEq (Fus.tensor γ) ((Fam.tensor γ).blockOp L)) ∧
        (∀ α β, HEq (Fus.fusionSynthesis α β)
          (Fam.blockedFusionSynthesis α β)) ∧
        ∀ α β, HEq (Fus.fusionAnalysis α β)
          (Fam.blockedFusionAnalysis α β) := by
  classical
  obtain ⟨L, hL, hSpan, hInjective, hFusion⟩ :=
    Fam.exists_positive_block_with_injective_fusion hBNT c hχ hLI
  obtain ⟨C, hC⟩ := hSpan.exists_mpo_block_left_inverse
  have hCoisometry : ∀ α β : Fin g,
      Fam.fusionIsometry α β * (Fam.fusionIsometry α β)ᴴ = 1 :=
    fun α β ↦
      Fam.fusionIsometry_mul_conjTranspose_eq_one_of_bnt_of_lengthIndependent
        hBNT c hχ hLI α β
  let Fus : CompleteZipperFusionFamily
      (Fin g) (Fin L → ι) :=
    { bondDim := Fam.bondDim
      bondDim_pos := hBNT.blocks_dim_pos
      tensor := fun γ ↦ (Fam.tensor γ).blockOp L
      tensor_injective := fun γ ↦ (hInjective γ)
      fusionMultiplicity := Fam.chi.dim
      fusionSynthesis := Fam.blockedFusionSynthesis
      fusionAnalysis := Fam.blockedFusionAnalysis
      analysis_mul_synthesis :=
        Fam.blockedFusionAnalysis_mul_blockedFusionSynthesis hCoisometry
      pairLetter_mul_synthesis := fun α β I J ↦ by
        obtain ⟨_, _, hRight, _⟩ := hFusion α β I J
        simpa [blockedUnweightedDirectSumLetter] using
          Fam.pairLetter_mul_blockedFusionSynthesis α β I J hRight
      analysis_mul_pairLetter := fun α β I J ↦ by
        obtain ⟨_, hLeft, _, _⟩ := hFusion α β I J
        simpa [blockedUnweightedDirectSumLetter] using
          Fam.blockedFusionAnalysis_mul_pairLetter α β I J hLeft
      pairLetter_eq_synthesis_mul_directSum_mul_analysis :=
        fun α β I J ↦ by
          obtain ⟨_, _, _, hRecon⟩ := hFusion α β I J
          simpa [blockedUnweightedDirectSumLetter] using
            Fam.pairLetter_eq_blockedFusionSynthesis_mul_directSum_mul_analysis
              α β I J hRecon
      blockLeftInverse := C
      blockLeftInverse_apply := hC }
  refine ⟨L, hL, Fus, rfl, rfl, ?_, ?_, ?_⟩
  · intro γ
    change HEq ((Fam.tensor γ).blockOp L)
      ((Fam.tensor γ).blockOp L)
    rfl
  · intro α β
    change HEq (Fam.blockedFusionSynthesis α β)
      (Fam.blockedFusionSynthesis α β)
    rfl
  · intro α β
    change HEq (Fam.blockedFusionAnalysis α β)
      (Fam.blockedFusionAnalysis α β)
    rfl

end MPOTensor.BNTFusionIsometryFamily

namespace MPOTensor.CompleteZipperFusionFamily

/-- When every analysis map is the conjugate transpose of the corresponding
synthesis map, the inverse printed $F$-matrix equals the conjugate transpose of
the printed $F$-matrix.

Source: arXiv:1511.08090, equation `Fmove` (lines 248--251) and lines 269--277. -/
theorem inversePrintedFMatrix_eq_conjTranspose
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {α : Type*} [Fintype α] [DecidableEq α]
    (Fus : CompleteZipperFusionFamily Λ α)
    (hAdj : ∀ a b, Fus.fusionAnalysis a b = (Fus.fusionSynthesis a b)ᴴ)
    (a b c d : Λ) :
    Fus.inversePrintedFMatrix a b c d = (Fus.printedFMatrix a b c d)ᴴ := by
  have hL : Fus.leftTripleAnalysis a b c d = (Fus.leftTripleSynthesis a b c d)ᴴ := by
    ext ⟨⟨e, μ, ν⟩, z⟩ ⟨⟨xa, xb⟩, xc⟩
    simp only [leftTripleAnalysis, leftTripleSynthesis, fusionTensorLeftInverse,
      fusionTensor, hAdj, Matrix.conjTranspose_apply, star_sum, star_mul]
  have hR : Fus.rightTripleAnalysis a b c d = (Fus.rightTripleSynthesis a b c d)ᴴ := by
    ext ⟨⟨f, l, s⟩, z⟩ ⟨⟨xa, xb⟩, xc⟩
    simp only [rightTripleAnalysis, rightTripleSynthesis, fusionTensorLeftInverse,
      fusionTensor, hAdj, Matrix.conjTranspose_apply, star_sum, star_mul]
  ext t q
  have h1 := congrArg Matrix.conjTranspose
    (Fus.rightTripleAnalysis_mul_leftTripleSynthesis_eq_smul_one a b c d q t)
  have h2 := Fus.leftTripleAnalysis_mul_rightTripleSynthesis_eq_smul_one a b c d t q
  have hLsub :
      ((Fus.leftTripleSynthesis a b c d).submatrix id (fun z ↦ (t, z)))ᴴ =
        (Fus.leftTripleAnalysis a b c d).submatrix (fun z ↦ (t, z)) id := by
    ext x y
    simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using
      (congrArg (fun M ↦ M (t, x) y) hL).symm
  have hRsub :
      ((Fus.rightTripleAnalysis a b c d).submatrix (fun z ↦ (q, z)) id)ᴴ =
        (Fus.rightTripleSynthesis a b c d).submatrix id (fun z ↦ (q, z)) := by
    ext x y
    have hR' := congrArg Matrix.conjTranspose hR
    simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using
      congrArg (fun M ↦ M x (q, y)) hR'
  rw [Matrix.conjTranspose_mul, hLsub, hRsub, h2, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one] at h1
  have h0 := congrArg (fun M ↦ M ⟨0, Fus.bondDim_pos d⟩ ⟨0, Fus.bondDim_pos d⟩) h1
  simpa [Matrix.conjTranspose_apply] using h0

/-- When analysis is the adjoint of synthesis, the printed $F$-matrix is
unitary (`F * Fᴴ = 1`).

Source: arXiv:1511.08090, equation `Fmove` (lines 248--251) and lines 269--277. -/
theorem printedFMatrix_mul_conjTranspose_eq_one
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {α : Type*} [Fintype α] [DecidableEq α]
    (Fus : CompleteZipperFusionFamily Λ α)
    (hAdj : ∀ a b, Fus.fusionAnalysis a b = (Fus.fusionSynthesis a b)ᴴ)
    (a b c d : Λ) :
    Fus.printedFMatrix a b c d * (Fus.printedFMatrix a b c d)ᴴ = 1 := by
  rw [← Fus.inversePrintedFMatrix_eq_conjTranspose hAdj]
  exact Fus.printedFMatrix_mul_inversePrintedFMatrix a b c d

/-- When analysis is the adjoint of synthesis, the printed $F$-matrix is
unitary (`Fᴴ * F = 1`).

Source: arXiv:1511.08090, equation `Fmove` (lines 248--251) and lines 269--277. -/
theorem conjTranspose_mul_printedFMatrix_eq_one
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {α : Type*} [Fintype α] [DecidableEq α]
    (Fus : CompleteZipperFusionFamily Λ α)
    (hAdj : ∀ a b, Fus.fusionAnalysis a b = (Fus.fusionSynthesis a b)ᴴ)
    (a b c d : Λ) :
    (Fus.printedFMatrix a b c d)ᴴ * Fus.printedFMatrix a b c d = 1 := by
  rw [← Fus.inversePrintedFMatrix_eq_conjTranspose hAdj]
  exact Fus.inversePrintedFMatrix_mul_printedFMatrix a b c d

end MPOTensor.CompleteZipperFusionFamily
