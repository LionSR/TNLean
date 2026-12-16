/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPDO.Fusion.BNTFusionIsometries
import TNLean.MPS.Operator.Product.BlockOp
import TNLean.MPS.CanonicalForm.BlockSeparation.Selectors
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
coisometry $U_{\alpha,\beta}U_{\alpha,\beta}^\dagger = 1$ is derived from
positive-length final-label selectors (`MPSTensor.HasBlockSelectorWords`), and
hence unconditionally from a source basis of normal tensors under length
independence.

## References

* arXiv:1606.00608, BNT definition and blocking, lines 271--274 and 317--345.
* arXiv:1606.00608, equation `Ualphabeta`, lines 986--993.
* arXiv:1606.00608, length independence, lines 995--1010.
* arXiv:1511.08090, fusion completeness and simultaneous inverse, lines
  181--191, 247--252, 269--277, and 427--431.

-/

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
  obtain ⟨L, hL, hSpanPair⟩ := hBNT.exists_blocked_wordTupleSpanTop_one
  have hSpanBlocked : MPSTensor.WordTupleSpanTop (fun γ ↦ (Fam.tensor γ).blockOp L) 1 :=
    (MPSTensor.wordTupleSpanTop_reindexPhysical_equiv
      (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ ↦ ι) (fun _ ↦ ι)).symm _ 1).mpr
      hSpanPair
  refine ⟨L, hL, hSpanBlocked, fun γ ↦ hSpanBlocked.isInjective_one γ, ?_⟩
  intro α β I J
  exact ⟨Fam.blocked_fusion_of_lengthIndependent c hχ hLI hL α β I J,
    Fam.fusionIsometry_mul_blocked_mulTensor_of_lengthIndependent c hχ hLI hL α β I J,
    Fam.blocked_mulTensor_mul_fusionIsometry_conjTranspose_of_lengthIndependent
      c hχ hLI hL α β I J,
    Fam.blocked_mulTensor_eq_conjTranspose_mul_unweightedDirectSum_mul
      c hχ hLI hL α β I J⟩

/-- A word of a finite length evaluates to the ordered product of its letters. -/
private theorem kraus_evalWord_ofFn_eq_prod {α κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : α → Matrix κ κ ℂ) {m : ℕ} (w : Fin m → α) :
    Kraus.evalWord X (List.ofFn w) = (List.ofFn fun l => X (w l)).prod := by
  induction m with
  | zero => simp only [List.ofFn_zero, Kraus.evalWord, List.prod_nil]
  | succ m ih =>
      simp only [List.ofFn_succ, Kraus.evalWord, List.prod_cons]
      congr 1
      exact ih (w ∘ Fin.succ)

/-- Finite scalar sums commute with a dependent block diagonal whose blocks
have a fixed identity Kronecker factor. -/
private theorem sum_sum_smul_blockDiagonal'_one_kronecker
    {ι κ₁ κ₂ : Type*} [DecidableEq ι] [Fintype κ₁] [Fintype κ₂]
    (m n : ι → ℕ) (c : κ₁ → κ₂ → ℂ)
    (A : (i : ι) → κ₁ → κ₂ → Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    (∑ a : κ₁, ∑ b : κ₂, c a b • Matrix.blockDiagonal' (fun i =>
      (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ) ⊗ₖ A i a b)) =
      Matrix.blockDiagonal' (fun i =>
        (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ) ⊗ₖ
          (∑ a : κ₁, ∑ b : κ₂, c a b • A i a b)) := by
  classical
  simp_rw [← Matrix.blockDiagonal'_smul]
  let blockDiagonalHom :=
    Matrix.blockDiagonal'AddMonoidHom
      (fun i => Fin (m i) × Fin (n i)) (fun i => Fin (m i) × Fin (n i)) ℂ
  change (∑ a : κ₁, ∑ b : κ₂, blockDiagonalHom (fun i =>
      c a b • ((1 : Matrix (Fin (m i)) (Fin (m i)) ℂ) ⊗ₖ A i a b))) =
    blockDiagonalHom (fun i =>
      (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ) ⊗ₖ
        (∑ a : κ₁, ∑ b : κ₂, c a b • A i a b))
  simp_rw [← map_sum blockDiagonalHom]
  congr 1
  funext i
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  by_cases hxy : x1 = y1
  · simp [Matrix.sum_apply, Matrix.smul_apply, hxy]
  · simp [Matrix.sum_apply, Matrix.smul_apply, hxy]

/-- **Positive-length final-label selectors make every pair fusion map surjective.**

Suppose that the positive trace-power coefficients are independent of the positive chain
length, and that common words of one positive length separate the labelled tensors. Then the
range projection of every fusion isometry is the identity.

The positivity of the selector length is essential: products of conjugated letters telescope
through `U† U = 1` only for nonempty words. The selector hypothesis is the finite-word form of
the simultaneous inverse at line 269 of arXiv:1511.08090. It is not derived here from
individual injectivity.

This is the support-completeness step behind the invertible total fusion matrix discussed in
arXiv:1511.08090, lines 181--191.

Source: arXiv:1606.00608, lines 995--1010; arXiv:1511.08090, lines 181--191,
247--252, and 269. -/
theorem fusionIsometry_mul_conjTranspose_eq_one_of_lengthIndependent_of_selectorWords
    (c : BNTLabelCoefficientFamily Λ)
    (hχ : c.HasPositiveLengthChiTracePowerForm Fam.chi)
    (hLI : c.LengthIndependent) {S : ℕ} (hS : 0 < S)
    (hSel : MPSTensor.HasBlockSelectorWords Fam.tensor S) (α β : Λ) :
    Fam.fusionIsometry α β * (Fam.fusionIsometry α β)ᴴ = 1 := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, S = n + 1 := ⟨S - 1, (Nat.succ_pred_eq_of_pos hS).symm⟩
  let U := Fam.fusionIsometry α β
  let A := mulTensor (Fam.tensor α) (Fam.tensor β)
  let D : ι × ι →
      Matrix ((γ : Λ) × (Fin (Fam.chi.dim α β γ) × Fin (Fam.bondDim γ)))
        ((γ : Λ) × (Fin (Fam.chi.dim α β γ) × Fin (Fam.bondDim γ))) ℂ :=
    fun ij => Matrix.blockDiagonal' fun γ =>
      (1 : Matrix (Fin (Fam.chi.dim α β γ)) (Fin (Fam.chi.dim α β γ)) ℂ) ⊗ₖ
        Fam.tensor γ ij
  have hU : Uᴴ * U = 1 := Fam.isometry α β
  have hletter (ij : ι × ι) : D ij = U * A ij * Uᴴ := by
    obtain ⟨i, k⟩ := ij
    simpa [U, A, D, Fam.chi_matrix_eq_one_of_lengthIndependent c hχ hLI] using
      (Fam.fusion α β i k).symm
  have hword (w : Fin (n + 1) → ι × ι) :
      Kraus.evalWord D (List.ofFn w) =
        U * Kraus.evalWord A (List.ofFn w) * Uᴴ := by
    rw [kraus_evalWord_ofFn_eq_prod, kraus_evalWord_ofFn_eq_prod]
    have hconj := MPOTensor.listProd_conj_of_conjTranspose_mul_self U hU
      (fun l => A (w l))
    simpa only [hletter] using hconj
  have hone : (fun γ =>
      (1 : Matrix (Fin (Fam.chi.dim α β γ))
        (Fin (Fam.chi.dim α β γ)) ℂ) ⊗ₖ
        (1 : Matrix (Fin (Fam.bondDim γ)) (Fin (Fam.bondDim γ)) ℂ)) =
      fun _ => 1 := by
    funext γ
    exact Matrix.one_kronecker_one
  have hDword : ∀ w : List (ι × ι),
      Kraus.evalWord D w = Matrix.blockDiagonal' fun γ =>
        (1 : Matrix (Fin (Fam.chi.dim α β γ))
          (Fin (Fam.chi.dim α β γ)) ℂ) ⊗ₖ
          Kraus.evalWord (Fam.tensor γ) w := by
    intro w
    induction w with
    | nil =>
        simp only [Kraus.evalWord]
        rw [hone]
        exact Matrix.blockDiagonal'_one.symm
    | cons ij w ih =>
        simp only [Kraus.evalWord, ih, D]
        rw [← Matrix.blockDiagonal'_mul]
        congr 1
        funext γ
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  choose coeff hSelf hOther using hSel
  have hcoeffTotal (γ : Λ) :
      (∑ ε : Λ, ∑ w : Fin (n + 1) → ι × ι,
        coeff ε w • Kraus.evalWord (Fam.tensor γ) (List.ofFn w)) = 1 := by
    rw [Finset.sum_eq_single γ]
    · exact hSelf γ
    · intro ε _ hε
      exact hOther ε γ hε.symm
    · simp
  have htotal :
      (∑ ε : Λ, ∑ w : Fin (n + 1) → ι × ι,
        coeff ε w • Kraus.evalWord D (List.ofFn w)) = 1 := by
    calc
      (∑ ε : Λ, ∑ w : Fin (n + 1) → ι × ι,
          coeff ε w • Kraus.evalWord D (List.ofFn w)) =
          Matrix.blockDiagonal' fun γ =>
            (1 : Matrix (Fin (Fam.chi.dim α β γ))
              (Fin (Fam.chi.dim α β γ)) ℂ) ⊗ₖ
              (∑ ε : Λ, ∑ w : Fin (n + 1) → ι × ι,
                coeff ε w •
                  Kraus.evalWord (Fam.tensor γ) (List.ofFn w)) := by
        simp_rw [hDword]
        exact sum_sum_smul_blockDiagonal'_one_kronecker
          (fun γ => Fam.chi.dim α β γ) Fam.bondDim coeff
          (fun γ _ w =>
            Kraus.evalWord (Fam.tensor γ) (List.ofFn w))
      _ = Matrix.blockDiagonal' fun γ =>
          (1 : Matrix (Fin (Fam.chi.dim α β γ))
            (Fin (Fam.chi.dim α β γ)) ℂ) ⊗ₖ
            (1 : Matrix (Fin (Fam.bondDim γ)) (Fin (Fam.bondDim γ)) ℂ) := by
        congr 1
        funext γ
        rw [hcoeffTotal]
      _ = 1 := by
        rw [hone]
        exact Matrix.blockDiagonal'_one
  let P := U * Uᴴ
  have hPword (w : Fin (n + 1) → ι × ι) :
      P * Kraus.evalWord D (List.ofFn w) =
        Kraus.evalWord D (List.ofFn w) := by
    rw [hword]
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
  calc
    U * Uᴴ = P := rfl
    _ = P * 1 := by rw [Matrix.mul_one]
    _ = P * (∑ ε : Λ, ∑ w : Fin (n + 1) → ι × ι,
        coeff ε w • Kraus.evalWord D (List.ofFn w)) := by rw [htotal]
    _ = ∑ ε : Λ, ∑ w : Fin (n + 1) → ι × ι,
        coeff ε w • Kraus.evalWord D (List.ofFn w) := by
      simp_rw [Matrix.mul_sum, Matrix.mul_smul, hPword]
    _ = 1 := htotal

/-- A source basis of normal tensors makes every length-independent pair
fusion isometry a coisometry.

The BNT hypothesis supplies a common positive word span.  Matrix-unit
selectors extracted from that span give the final-label selectors required by
`fusionIsometry_mul_conjTranspose_eq_one_of_lengthIndependent_of_selectorWords`.
Thus neither selectors nor coisometry are additional hypotheses.

This is a derived argument from arXiv:1606.00608, BNT separation at lines
317--345, equation `Ualphabeta` at lines 986--993, and length independence at
lines 995--1010.  The simultaneous-inverse interpretation agrees with
arXiv:1511.08090, lines 269--277 and 427--431. -/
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
  have hBlockSelectors :=
    MPSTensor.hasBlockSelectorWords_of_wordTupleSpanTop Fam.tensor hSpan
  exact Fam.fusionIsometry_mul_conjTranspose_eq_one_of_lengthIndependent_of_selectorWords
    c hχ hLI hS hBlockSelectors α β

end MPOTensor.BNTFusionIsometryFamily
