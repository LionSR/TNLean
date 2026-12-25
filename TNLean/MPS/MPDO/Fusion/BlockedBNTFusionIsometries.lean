/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Fusion.BNTFusionIsometries
public import TNLean.MPS.Operator.Product.BlockOp
public import TNLean.MPS.CanonicalForm.Definitions
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
import TNLean.MPS.Operator.PairAlphabet
import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousBlocking

/-!
# Blocking the length-independent BNT fusion isometries

The basis of normal tensors admits one common positive physical blocking for
which the labelled tensors are simultaneously injective.  At that same block
length, the fusion isometries of Theorem IV.13 satisfy the unweighted fusion
identity and both zipper orientations.

The exclusion of the empty block is essential.  At block length zero the
conjugated fusion identity would assert that the fusion isometry is also a
coisometry, which is not an assumption of Theorem IV.13.  Instead, pair
coisometry $U_{\alpha,\beta}U_{\alpha,\beta}^\dagger = 1$ is derived, under length
independence, from the common positive length at which the tuples of words of a
basis of normal tensors span the product of the matrix algebras.

## References

* arXiv:1606.00608, BNT definition and blocking, lines 271--274 and 317--345.
* arXiv:1606.00608, equation `Ualphabeta`, lines 986--993.
* arXiv:1606.00608, length independence, lines 995--1010.
* arXiv:1511.08090, fusion completeness and simultaneous inverse, lines
  181--191, 247--252, 269--277, and 427--431.

-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder Kronecker
open Matrix

namespace MPOTensor.BNTFusionIsometryFamily

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (Fam : MPOTensor.BNTFusionIsometryFamily Λ ι)

/-- The unweighted direct-sum letter obtained after blocking a positive
number of physical sites.  Its multiplicity space for the label `γ` is the
chi space of `χ_{α,β,γ}`.

Source: arXiv:1606.00608, equation `Ualphabeta`, lines 986--993, specialized
by the length-independence observation at lines 995--1010. -/
noncomputable def blockedUnweightedDirectSumLetter
    (L : ℕ) (α β : Λ) (I J : Fin L → ι) :
    Matrix ((γ : Λ) × (Fin (Fam.chi.dim α β γ) × Fin (Fam.bondDim γ)))
      ((γ : Λ) × (Fin (Fam.chi.dim α β γ) × Fin (Fam.bondDim γ))) ℂ :=
  Matrix.blockDiagonal' fun γ =>
    (1 : Matrix (Fin (Fam.chi.dim α β γ))
      (Fin (Fam.chi.dim α β γ)) ℂ) ⊗ₖ
        (Fam.tensor γ).blockOp L (I, J)

/-- The fusion identity transported through a positive physical block.  The
same fusion map conjugates a blocked product letter onto the unweighted direct
sum of the blocked labelled letters.

Source: arXiv:1606.00608, equation `Ualphabeta`, lines 986--993, and length
independence at lines 995--1010. -/
theorem blocked_fusion_of_lengthIndependent
    (c : BNTLabelCoefficientFamily Λ)
    (hχ : c.HasPositiveLengthChiTracePowerForm Fam.chi)
    (hLI : c.LengthIndependent) {L : ℕ} (hL : 0 < L)
    (α β : Λ) (I J : Fin L → ι) :
    Fam.fusionIsometry α β *
          mulTensor ((Fam.tensor α).blockOp L)
            ((Fam.tensor β).blockOp L) (I, J) *
        (Fam.fusionIsometry α β)ᴴ =
      Fam.blockedUnweightedDirectSumLetter L α β I J := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 :=
    ⟨L - 1, (Nat.succ_pred_eq_of_pos hL).symm⟩
  rw [← blockOp_mulTensor (Fam.tensor α) (Fam.tensor β)]
  simp only [blockOp_apply_eq_evalWord, MPOTensor.evalWord_ofFn]
  let F : Fin (n + 1) →
      Matrix (Fin (Fam.bondDim α * Fam.bondDim β))
        (Fin (Fam.bondDim α * Fam.bondDim β)) ℂ :=
    fun l ↦ mulTensor (Fam.tensor α) (Fam.tensor β) (I l, J l)
  let G : ∀ γ : Λ, Fin (n + 1) →
      Matrix (Fin (Fam.bondDim γ)) (Fin (Fam.bondDim γ)) ℂ :=
    fun γ l ↦ Fam.tensor γ (I l, J l)
  unfold blockedUnweightedDirectSumLetter
  simp only [blockOp_apply_eq_evalWord, MPOTensor.evalWord_ofFn]
  change Fam.fusionIsometry α β * (List.ofFn F).prod *
      (Fam.fusionIsometry α β)ᴴ =
    Matrix.blockDiagonal' fun γ ↦
      (1 : Matrix (Fin (Fam.chi.dim α β γ))
        (Fin (Fam.chi.dim α β γ)) ℂ) ⊗ₖ (List.ofFn (G γ)).prod
  calc
    _ = (List.ofFn fun l ↦ Fam.fusionIsometry α β * F l *
        (Fam.fusionIsometry α β)ᴴ).prod :=
      (listProd_conj_of_conjTranspose_mul_self
        (Fam.fusionIsometry α β) (Fam.isometry α β) F).symm
    _ = (List.ofFn fun l ↦ Matrix.blockDiagonal' fun γ ↦
        Fam.chi.matrix α β γ ⊗ₖ G γ l).prod := by
      congr 1
      rw [List.ofFn_inj]
      funext l
      exact Fam.fusion α β (I l) (J l)
    _ = Matrix.blockDiagonal' (fun γ ↦
        ((Fam.chi.matrix α β γ) ^ (n + 1)) ⊗ₖ
          (List.ofFn (G γ)).prod) := by
      rw [listProd_blockDiagonal'_kronecker]
    _ = Matrix.blockDiagonal' (fun γ ↦
        (1 : Matrix (Fin (Fam.chi.dim α β γ))
          (Fin (Fam.chi.dim α β γ)) ℂ) ⊗ₖ
            (List.ofFn (G γ)).prod) := by
      simp_rw [Fam.chi_matrix_eq_one_of_lengthIndependent c hχ hLI]
      simp

/-- The left zipper identity for the same positive physical blocking.

Source: arXiv:1606.00608, lines 986--1010; arXiv:1511.08090, equation
`zippercondition2`, lines 193--196. -/
theorem fusionIsometry_mul_blocked_mulTensor_of_lengthIndependent
    (c : BNTLabelCoefficientFamily Λ)
    (hχ : c.HasPositiveLengthChiTracePowerForm Fam.chi)
    (hLI : c.LengthIndependent) {L : ℕ} (hL : 0 < L)
    (α β : Λ) (I J : Fin L → ι) :
    Fam.fusionIsometry α β *
        mulTensor ((Fam.tensor α).blockOp L)
          ((Fam.tensor β).blockOp L) (I, J) =
      Fam.blockedUnweightedDirectSumLetter L α β I J *
        Fam.fusionIsometry α β := by
  calc
    _ = (Fam.fusionIsometry α β *
          mulTensor ((Fam.tensor α).blockOp L)
            ((Fam.tensor β).blockOp L) (I, J) *
          (Fam.fusionIsometry α β)ᴴ) *
        Fam.fusionIsometry α β := by
      rw [Matrix.mul_assoc, Fam.isometry, Matrix.mul_one]
    _ = _ := by
      rw [Fam.blocked_fusion_of_lengthIndependent c hχ hLI hL]

/-- The right zipper identity for the same positive physical blocking.

Source: arXiv:1606.00608, lines 986--1010; arXiv:1511.08090, equation
`zippercondition2`, lines 198--200. -/
theorem blocked_mulTensor_mul_fusionIsometry_conjTranspose_of_lengthIndependent
    (c : BNTLabelCoefficientFamily Λ)
    (hχ : c.HasPositiveLengthChiTracePowerForm Fam.chi)
    (hLI : c.LengthIndependent) {L : ℕ} (hL : 0 < L)
    (α β : Λ) (I J : Fin L → ι) :
    mulTensor ((Fam.tensor α).blockOp L)
          ((Fam.tensor β).blockOp L) (I, J) *
        (Fam.fusionIsometry α β)ᴴ =
      (Fam.fusionIsometry α β)ᴴ *
        Fam.blockedUnweightedDirectSumLetter L α β I J := by
  calc
    _ = (Fam.fusionIsometry α β)ᴴ *
        (Fam.fusionIsometry α β *
          mulTensor ((Fam.tensor α).blockOp L)
            ((Fam.tensor β).blockOp L) (I, J) *
          (Fam.fusionIsometry α β)ᴴ) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Fam.isometry,
        Matrix.one_mul]
    _ = _ := by
      rw [Fam.blocked_fusion_of_lengthIndependent c hχ hLI hL]

/-- Literal reconstruction of a blocked product letter through the fusion
isometry and the unweighted blocked direct sum.

Source: arXiv:1606.00608, lines 986--1010; arXiv:1511.08090, equation
`inversegaugeone`, lines 181--191. -/
theorem blocked_mulTensor_eq_conjTranspose_mul_unweightedDirectSum_mul
    (c : BNTLabelCoefficientFamily Λ)
    (hχ : c.HasPositiveLengthChiTracePowerForm Fam.chi)
    (hLI : c.LengthIndependent) {L : ℕ} (hL : 0 < L)
    (α β : Λ) (I J : Fin L → ι) :
    mulTensor ((Fam.tensor α).blockOp L)
        ((Fam.tensor β).blockOp L) (I, J) =
      (Fam.fusionIsometry α β)ᴴ *
        Fam.blockedUnweightedDirectSumLetter L α β I J *
        Fam.fusionIsometry α β := by
  calc
    _ = ((Fam.fusionIsometry α β)ᴴ * Fam.fusionIsometry α β) *
          mulTensor ((Fam.tensor α).blockOp L)
            ((Fam.tensor β).blockOp L) (I, J) *
          ((Fam.fusionIsometry α β)ᴴ * Fam.fusionIsometry α β) := by
      rw [Fam.isometry, Matrix.one_mul, Matrix.mul_one]
    _ = (Fam.fusionIsometry α β)ᴴ *
        (Fam.fusionIsometry α β *
          mulTensor ((Fam.tensor α).blockOp L)
            ((Fam.tensor β).blockOp L) (I, J) *
          (Fam.fusionIsometry α β)ᴴ) *
        Fam.fusionIsometry α β := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [Fam.blocked_fusion_of_lengthIndependent c hχ hLI hL]

/-- A basis of normal tensors and its length-independent fusion isometries have
one common positive block length at which all labelled MPO tensors are
injective and all four unweighted fusion identities hold.

The block length is obtained from the BNT property; it is not an additional
hypothesis.  After the length-independent specialization, the multiplicity
for the label `γ` is `Fam.chi.dim α β γ`, the dimension of the chi space.

Source: arXiv:1606.00608, BNT blocking at lines 317--345, equation
`Ualphabeta` at lines 986--993, and length independence at lines 995--1010. -/
theorem exists_positive_block_with_injective_fusion
    {g D : ℕ} (Fam : MPOTensor.BNTFusionIsometryFamily (Fin g) ι)
    {A : MPTensor (ι × ι) (Fin D)}
    (hBNT : MPSTensor.IsBasisOfNormalTensors A
      (fun γ : Fin g ↦ ⟨Fam.bondDim γ, Fam.tensor γ⟩))
    (c : BNTLabelCoefficientFamily (Fin g))
    (hχ : c.HasPositiveLengthChiTracePowerForm Fam.chi)
    (hLI : c.LengthIndependent) :
    ∃ L : ℕ, 0 < L ∧
      MPSTensor.WordTupleSpanTop (fun γ ↦ (Fam.tensor γ).blockOp L) 1 ∧
      (∀ γ, Kraus.IsInjective ((Fam.tensor γ).blockOp L)) ∧
      ∀ (α β : Fin g) (I J : Fin L → ι),
        (Fam.fusionIsometry α β *
              mulTensor ((Fam.tensor α).blockOp L)
                ((Fam.tensor β).blockOp L) (I, J) *
            (Fam.fusionIsometry α β)ᴴ =
          Fam.blockedUnweightedDirectSumLetter L α β I J) ∧
        (Fam.fusionIsometry α β *
              mulTensor ((Fam.tensor α).blockOp L)
                ((Fam.tensor β).blockOp L) (I, J) =
          Fam.blockedUnweightedDirectSumLetter L α β I J *
            Fam.fusionIsometry α β) ∧
        (mulTensor ((Fam.tensor α).blockOp L)
              ((Fam.tensor β).blockOp L) (I, J) *
            (Fam.fusionIsometry α β)ᴴ =
          (Fam.fusionIsometry α β)ᴴ *
            Fam.blockedUnweightedDirectSumLetter L α β I J) ∧
        (mulTensor ((Fam.tensor α).blockOp L)
              ((Fam.tensor β).blockOp L) (I, J) =
          (Fam.fusionIsometry α β)ᴴ *
            Fam.blockedUnweightedDirectSumLetter L α β I J *
            Fam.fusionIsometry α β) := by
  obtain ⟨L, hL, hSpanPair⟩ := hBNT.exists_positive_wordTupleSpanTop
  have hSpanBlocked : MPSTensor.WordTupleSpanTop (fun γ ↦ (Fam.tensor γ).blockOp L) 1 :=
    (MPSTensor.wordTupleSpanTop_reindexPhysical_equiv
      (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ ↦ ι) (fun _ ↦ ι)).symm _ 1).mpr
      (MPSTensor.wordTupleSpanTop_block_one _ hSpanPair)
  refine ⟨L, hL, hSpanBlocked, fun γ ↦ hSpanBlocked.isInjective_one γ, ?_⟩
  intro α β I J
  exact ⟨Fam.blocked_fusion_of_lengthIndependent c hχ hLI hL α β I J,
    Fam.fusionIsometry_mul_blocked_mulTensor_of_lengthIndependent c hχ hLI hL α β I J,
    Fam.blocked_mulTensor_mul_fusionIsometry_conjTranspose_of_lengthIndependent
      c hχ hLI hL α β I J,
    Fam.blocked_mulTensor_eq_conjTranspose_mul_unweightedDirectSum_mul
      c hχ hLI hL α β I J⟩

/-- A source basis of normal tensors makes every length-independent pair
fusion isometry a coisometry.

The words `w` of one common positive length `S` have tuples `(M_γ^w)_γ` spanning the product of the
matrix algebras. For such a word, `1 ⊗ M_γ^w` summed over `γ` is `U A^w U†`, where `A` is the
product tensor, so it is fixed by left multiplication with `U U†`; since `S > 0`, the conjugated
letters telescope through `U† U = 1`. By linearity `U U†` fixes the block-diagonal matrix of every
tuple, in particular the identity.

This is a derived argument from arXiv:1606.00608, BNT separation at lines
317--345, equation `Ualphabeta` at lines 986--993, and length independence at
lines 995--1010.  The simultaneous-inverse interpretation agrees with
arXiv:1511.08090, lines 181--191, 247--252, 269--277 and 427--431. -/
theorem fusionIsometry_mul_conjTranspose_eq_one_of_bnt_of_lengthIndependent
    {g D : ℕ} (Fam : BNTFusionIsometryFamily (Fin g) ι)
    {A : MPTensor (ι × ι) (Fin D)}
    (hBNT : MPSTensor.IsBasisOfNormalTensors A
      (fun γ : Fin g ↦ ⟨Fam.bondDim γ, Fam.tensor γ⟩))
    (c : BNTLabelCoefficientFamily (Fin g))
    (hχ : c.HasPositiveLengthChiTracePowerForm Fam.chi)
    (hLI : c.LengthIndependent) (α β : Fin g) :
    Fam.fusionIsometry α β * (Fam.fusionIsometry α β)ᴴ = 1 := by
  obtain ⟨S, hS, hSpan⟩ := hBNT.exists_positive_wordTupleSpanTop
  obtain ⟨n, rfl⟩ : ∃ n, S = n + 1 := ⟨S - 1, (Nat.succ_pred_eq_of_pos hS).symm⟩
  set U := Fam.fusionIsometry α β with hUdef
  let φ : ((γ : Fin g) → Matrix (Fin (Fam.bondDim γ)) (Fin (Fam.bondDim γ)) ℂ) →
      Matrix ((γ : Fin g) × (Fin (Fam.chi.dim α β γ) × Fin (Fam.bondDim γ)))
        ((γ : Fin g) × (Fin (Fam.chi.dim α β γ) × Fin (Fam.bondDim γ))) ℂ :=
    fun M ↦ Matrix.blockDiagonal' fun γ ↦
      (1 : Matrix (Fin (Fam.chi.dim α β γ)) (Fin (Fam.chi.dim α β γ)) ℂ) ⊗ₖ M γ
  have hU : Uᴴ * U = 1 := Fam.isometry α β
  have hφ_one : φ 1 = 1 := by
    simp only [φ, Pi.one_apply, Matrix.one_kronecker_one]
    exact Matrix.blockDiagonal'_one
  have hφ_mul : ∀ M N, φ (M * N) = φ M * φ N := fun M N ↦ by
    simp only [φ, Pi.mul_apply, ← Matrix.blockDiagonal'_mul, ← Matrix.mul_kronecker_mul, one_mul]
  have hword : ∀ w : Fin (n + 1) → ι × ι, φ (MPSTensor.wordTuple Fam.tensor (n + 1) w) =
      U * Kraus.evalWord (mulTensor (Fam.tensor α) (Fam.tensor β)) (List.ofFn w) * Uᴴ := fun w ↦ by
    have hletter : ∀ ij : ι × ι, φ (fun γ ↦ Fam.tensor γ ij) =
        U * mulTensor (Fam.tensor α) (Fam.tensor β) ij * Uᴴ := fun ij ↦ by
      simpa [φ, U, Fam.chi_matrix_eq_one_of_lengthIndependent c hχ hLI] using
        (Fam.fusion α β ij.1 ij.2).symm
    have hprod : ∀ l : List (ι × ι), φ (fun γ ↦ Kraus.evalWord (Fam.tensor γ) l) =
        (l.map fun ij ↦ φ fun γ ↦ Fam.tensor γ ij).prod := fun l ↦ by
      induction l with
      | nil => exact hφ_one
      | cons ij l ih => rw [List.map_cons, List.prod_cons, ← ih, ← hφ_mul]; rfl
    rw [kraus_evalWord_ofFn, evalWord_ofFn, ← listProd_conj_of_conjTranspose_mul_self U hU]
    simp only [← hletter]
    exact (hprod _).trans (by rw [List.map_ofFn]; rfl)
  have hfix : ∀ M, U * Uᴴ * φ M = φ M := fun M ↦ by
    have hM : M ∈ Submodule.span ℂ (Set.range (MPSTensor.wordTuple Fam.tensor (n + 1))) := by
      rw [hSpan]; exact Submodule.mem_top
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨w, rfl⟩ := hM
      rw [hword, Matrix.mul_assoc U Uᴴ, Matrix.mul_assoc U _ Uᴴ, ← Matrix.mul_assoc Uᴴ U, hU,
        Matrix.one_mul]
    | zero =>
      have hzero : φ 0 = 0 := by
        simp only [φ, Pi.zero_apply, Matrix.kronecker_zero]
        exact Matrix.blockDiagonal'_zero
      rw [hzero, Matrix.mul_zero]
    | add M N _ _ hM hN =>
      have hadd : φ (M + N) = φ M + φ N := by
        simp only [φ, Pi.add_apply, Matrix.kronecker_add]
        exact Matrix.blockDiagonal'_add _ _
      rw [hadd, Matrix.mul_add, hM, hN]
    | smul z M _ hM =>
      have hsmul : φ (z • M) = z • φ M := by
        simp only [φ, Pi.smul_apply, Matrix.kronecker_smul]
        exact Matrix.blockDiagonal'_smul z _
      rw [hsmul, Matrix.mul_smul, hM]
  simpa only [hφ_one, Matrix.mul_one] using hfix 1

end MPOTensor.BNTFusionIsometryFamily
