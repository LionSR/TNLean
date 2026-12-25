/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.DirectSum.SectorDecomposition

/-!
# Similarity of direct sums with matched blocks

Two weighted direct sums whose blocks are matched by a bijection, each matched pair being related
by a similarity, are related by one similarity: the permutation of the blocks times the direct sum
of the blockwise similarities.

The similarities are pairs of mutually inverse rectangular matrices, `Matrix m n ℂ` and
`Matrix n m ℂ`, so that no identification of the equal bond dimensions `m = n` enters.

## Main statements

* `MPSTensor.exists_conj_toTensorFromBlocks_of_matched`: the statement for families of blocks.
* `MPSTensor.SectorDecomposition.exists_conj_toTensor_of_matched`: the statement for sector
  decompositions, where the basis tensors and the copies of each are matched.
* `MPSTensor.SectorDecomposition.exists_conj_toTensorFromBlocks_of_matched`: the statement for a
  direct sum and its grouping into sectors.
* `MPSTensor.SectorDecomposition.exists_conj_toTensor_of_matched_weights`: the case where the
  phases of the blocks cancel against those of the weights.

## References

* arXiv:1606.00608, Appendix MPV, lines 1189--1192.
* arXiv:1708.00029, line 653 and line 690.
-/

@[expose] public section

open MPTensor

open scoped Matrix

namespace MPSTensor

variable {α : Type*}

/-- A block-diagonal matrix with its blocks permuted. -/
private lemma blockDiagonal'_submatrix_sigmaCongrLeft {J J' : Type*} [DecidableEq J]
    [DecidableEq J'] {m : J' → Type*} (e : J ≃ J') (M : ∀ y, Matrix (m y) (m y) ℂ) :
    (Matrix.blockDiagonal' M).submatrix (Equiv.sigmaCongrLeft e) (Equiv.sigmaCongrLeft e) =
      Matrix.blockDiagonal' fun x => M (e x) := by
  ext ⟨x, a⟩ ⟨y, b⟩
  by_cases h : x = y
  · subst h
    simp [Equiv.sigmaCongrLeft_apply]
  · simp [Equiv.sigmaCongrLeft_apply, Matrix.blockDiagonal'_apply_ne, h, e.injective.ne h]

/-- **Similarity of direct sums with matched blocks.**

Let the blocks `A x` with weights `μ x`, and `B y` with weights `μ' y`, be numbered by `a` and `b`,
and let `e` match them so that `μ x A_x^i = μ'_{e x} X_x B_{e x}^i X'_x` with `X_x`, `X'_x` mutually
inverse. Then one pair of mutually inverse matrices relates the two direct sums, for every
rescaling of the matched weights by common factors `c y`. It is isometric if the `X_x` are.

This is the matrix `⊕_k (𝟙_{r_k} ⊗ X_k)` of arXiv:1606.00608, line 1191, and the matrix
`Y = ⊕_j T_j ⊗ Y_j` of arXiv:1708.00029, line 690. -/
theorem exists_conj_toTensorFromBlocks_of_matched {J J' : Type*} {r r' : ℕ}
    (a : Fin r ≃ J) (b : Fin r' ≃ J') (e : J ≃ J') {dim : J → ℕ} {dim' : J' → ℕ}
    (μ : J → ℂ) (A : ∀ x, MPTensor α (Fin (dim x)))
    (μ' : J' → ℂ) (B : ∀ y, MPTensor α (Fin (dim' y)))
    (X : ∀ x, Matrix (Fin (dim x)) (Fin (dim' (e x))) ℂ)
    (X' : ∀ x, Matrix (Fin (dim' (e x))) (Fin (dim x)) ℂ)
    (hXX' : ∀ x, X x * X' x = 1) (hX'X : ∀ x, X' x * X x = 1)
    (hrel : ∀ x i, μ x • A x i = μ' (e x) • (X x * B (e x) i * X' x)) :
    ∃ (Y : Matrix (Fin (∑ s, dim (a s))) (Fin (∑ t, dim' (b t))) ℂ)
      (Y' : Matrix (Fin (∑ t, dim' (b t))) (Fin (∑ s, dim (a s))) ℂ),
      Y * Y' = 1 ∧ Y' * Y = 1 ∧ ((∀ x, X' x = (X x)ᴴ) → Y' = Yᴴ) ∧
      ∀ (c : J' → ℂ) (i : α),
        toTensorFromBlocks (μ := fun s => c (e (a s)) * μ (a s)) (fun s => A (a s)) i =
          Y * toTensorFromBlocks (μ := fun t => c (b t) * μ' (b t)) (fun t => B (b t)) i *
            Y' := by
  classical
  have := Fintype.ofEquiv _ a
  let p : Fin (∑ s, dim (a s)) ≃ (x : J) × Fin (dim x) :=
    finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrLeft (β := fun x => Fin (dim x)) a)
  let q₀ : Fin (∑ t, dim' (b t)) ≃ (y : J') × Fin (dim' y) :=
    finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrLeft (β := fun y => Fin (dim' y)) b)
  let q : Fin (∑ t, dim' (b t)) ≃ (x : J) × Fin (dim' (e x)) :=
    q₀.trans (Equiv.sigmaCongrLeft (β := fun y => Fin (dim' y)) e).symm
  have hq : Equiv.sigmaCongrLeft (β := fun y => Fin (dim' y)) e ∘ q = q₀ :=
    funext fun t => Equiv.apply_symm_apply _ _
  have hA : ∀ (ν : J → ℂ) (i : α),
      toTensorFromBlocks (μ := fun s => ν (a s)) (fun s => A (a s)) i =
        (Matrix.blockDiagonal' fun x => ν x • A x i).submatrix p p := fun ν i => by
    rw [show (p : _ → _) = Equiv.sigmaCongrLeft a ∘ finSigmaFinEquiv.symm from rfl,
      ← Matrix.submatrix_submatrix, blockDiagonal'_submatrix_sigmaCongrLeft]
    rfl
  have hB : ∀ (ν : J' → ℂ) (i : α),
      toTensorFromBlocks (μ := fun t => ν (b t)) (fun t => B (b t)) i =
        (Matrix.blockDiagonal' fun x => ν (e x) • B (e x) i).submatrix q q := fun ν i => by
    rw [← blockDiagonal'_submatrix_sigmaCongrLeft e fun y => ν y • B y i,
      Matrix.submatrix_submatrix, hq,
      show (q₀ : _ → _) = Equiv.sigmaCongrLeft b ∘ finSigmaFinEquiv.symm from rfl,
      ← Matrix.submatrix_submatrix, blockDiagonal'_submatrix_sigmaCongrLeft]
    rfl
  refine ⟨(Matrix.blockDiagonal' X).submatrix p q, (Matrix.blockDiagonal' X').submatrix q p,
    ?_, ?_, fun h => ?_, fun c i => ?_⟩
  · rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal'_mul, funext hXX',
      ← Pi.one_def, Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal'_mul, funext hX'X,
      ← Pi.one_def, Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.conjTranspose_submatrix, Matrix.blockDiagonal'_conjTranspose, funext h]
  · rw [hA fun x => c (e x) * μ x, hB fun y => c y * μ' y, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    congr 2
    funext x
    rw [mul_smul, hrel, smul_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- **Similarity of sector decompositions with matched sectors.**

Let `β` match the basis tensors of `P` with those of `Q`, let `τ j` match their copies, and let
each copy of `P.basis j`, with the weight `w j q` in place of `P.weight j q`, be similar to the
matched weighted copy of `Q.basis (β j)`. Then one similarity relates the two assembled tensors. -/
theorem SectorDecomposition.exists_conj_toTensor_of_matched {P Q : SectorDecomposition α}
    (β : Fin P.basisCount ≃ Fin Q.basisCount)
    (τ : ∀ j, Fin (P.copies j) ≃ Fin (Q.copies (β j)))
    (w : ∀ j, Fin (P.copies j) → ℂ)
    (X : ∀ j, Matrix (Fin (P.basisDim j)) (Fin (Q.basisDim (β j))) ℂ)
    (X' : ∀ j, Matrix (Fin (Q.basisDim (β j))) (Fin (P.basisDim j)) ℂ)
    (hXX' : ∀ j, X j * X' j = 1) (hX'X : ∀ j, X' j * X j = 1)
    (hrel : ∀ j q i, w j q • P.basis j i =
      Q.weight (β j) (τ j q) • (X j * Q.basis (β j) i * X' j)) :
    ∃ (Y : Matrix (Fin P.totalDim) (Fin Q.totalDim) ℂ)
      (Y' : Matrix (Fin Q.totalDim) (Fin P.totalDim) ℂ),
      Y * Y' = 1 ∧ Y' * Y = 1 ∧ ((∀ j, X' j = (X j)ᴴ) → Y' = Yᴴ) ∧
      ∀ i, toTensorFromBlocks
          (μ := fun s => w (P.flatIndexEquiv.symm s).1 (P.flatIndexEquiv.symm s).2) P.flatBasis i =
        Y * Q.toTensor i * Y' := by
  obtain ⟨Y, Y', h₁, h₂, h₃, h₄⟩ := exists_conj_toTensorFromBlocks_of_matched
    P.flatIndexEquiv.symm Q.flatIndexEquiv.symm (Equiv.sigmaCongr β τ)
    (dim := fun x => P.basisDim x.1) (dim' := fun y => Q.basisDim y.1)
    (fun x => w x.1 x.2) (fun x => P.basis x.1) (fun y => Q.weight y.1 y.2) (fun y => Q.basis y.1)
    (fun x => X x.1) (fun x => X' x.1) (fun x => hXX' x.1) (fun x => hX'X x.1)
    (fun x i => hrel x.1 x.2 i)
  refine ⟨Y, Y', h₁, h₂, fun h => h₃ fun x => h x.1, fun i => ?_⟩
  have := h₄ (fun _ => 1) i
  simp only [one_mul] at this
  exact this

/-- **Similarity of a direct sum with its grouping into sectors.**

Let `e` identify the copies of the sectors of `P` with the blocks `A k` of a direct sum with weights
`μ`, and let each weighted block be similar to the matching weighted copy. Then one similarity
relates the direct sum to the assembled tensor of `P`, for every rescaling `c` of the copies.

This is the grouping of arXiv:1606.00608, lines 281--301, and of arXiv:1708.00029, lines
286--305. -/
theorem SectorDecomposition.exists_conj_toTensorFromBlocks_of_matched {P : SectorDecomposition α}
    {r : ℕ} {dim : Fin r → ℕ} (e : ((j : Fin P.basisCount) × Fin (P.copies j)) ≃ Fin r)
    (μ : Fin r → ℂ) (A : ∀ k, MPTensor α (Fin (dim k)))
    (X : ∀ y, Matrix (Fin (dim (e y))) (Fin (P.basisDim y.1)) ℂ)
    (X' : ∀ y, Matrix (Fin (P.basisDim y.1)) (Fin (dim (e y))) ℂ)
    (hXX' : ∀ y, X y * X' y = 1) (hX'X : ∀ y, X' y * X y = 1)
    (hrel : ∀ y i, μ (e y) • A (e y) i = P.weight y.1 y.2 • (X y * P.basis y.1 i * X' y)) :
    ∃ (Y : Matrix (Fin (∑ k, dim k)) (Fin P.totalDim) ℂ)
      (Y' : Matrix (Fin P.totalDim) (Fin (∑ k, dim k)) ℂ),
      Y * Y' = 1 ∧ Y' * Y = 1 ∧ ((∀ y, X' y = (X y)ᴴ) → Y' = Yᴴ) ∧
      ∀ (c : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ) (i : α),
        toTensorFromBlocks (μ := fun k => c (e.symm k).1 (e.symm k).2 * μ k) A i =
          Y * toTensorFromBlocks (μ := fun s => c (P.flatIndexEquiv.symm s).1
              (P.flatIndexEquiv.symm s).2 * P.flatWeight s) P.flatBasis i * Y' := by
  obtain ⟨Y', Y, h₁, h₂, h₃, h₄⟩ : ∃ (Y' : Matrix (Fin P.totalDim) (Fin (∑ k, dim k)) ℂ)
      (Y : Matrix (Fin (∑ k, dim k)) (Fin P.totalDim) ℂ),
      Y' * Y = 1 ∧ Y * Y' = 1 ∧ ((∀ y, X y = (X' y)ᴴ) → Y = Y'ᴴ) ∧ ∀ (c : Fin r → ℂ) (i : α),
        toTensorFromBlocks (μ := fun s => c (e (P.flatIndexEquiv.symm s)) * P.flatWeight s)
          P.flatBasis i = Y' * toTensorFromBlocks (μ := fun k => c k * μ k) A i * Y :=
    MPSTensor.exists_conj_toTensorFromBlocks_of_matched
      P.flatIndexEquiv.symm (Equiv.refl (Fin r)) e (dim := fun y => P.basisDim y.1)
      (fun y => P.weight y.1 y.2) (fun y => P.basis y.1) μ A X' X hX'X hXX' fun y i => by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, hrel, Matrix.mul_smul, Matrix.smul_mul,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, hX'X, Matrix.one_mul, Matrix.mul_assoc, hX'X,
          Matrix.mul_one]
  refine ⟨Y, Y', h₂, h₁, fun h => ?_, fun c i => ?_⟩
  · rw [h₃ fun y => by rw [h y, Matrix.conjTranspose_conjTranspose],
      Matrix.conjTranspose_conjTranspose]
  · have hc y : c (e.symm (e y)).1 (e.symm (e y)).2 = c y.1 y.2 := by rw [e.symm_apply_apply]
    have := h₄ (fun k => c (e.symm k).1 (e.symm k).2) i
    simp only [hc] at this
    rw [this, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, h₂, Matrix.mul_one,
      ← Matrix.mul_assoc, h₂, Matrix.one_mul]

/-- A similarity across an identification `D₁ = D₂` of bond dimensions is a pair of mutually
inverse rectangular matrices. -/
theorem exists_rectangular_conj_of_cast {D₁ D₂ : ℕ} (h : D₁ = D₂) {ζ : ℂ}
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} (X : GL (Fin D₂) ℂ)
    (hX : ∀ i, B i = ζ • ((X : Matrix (Fin D₂) (Fin D₂) ℂ) *
      (cast (congr_arg (fun n => MPTensor α (Fin n)) h) A) i *
      ((X⁻¹ : GL (Fin D₂) ℂ) : Matrix (Fin D₂) (Fin D₂) ℂ))) :
    ∃ (Y : Matrix (Fin D₂) (Fin D₁) ℂ) (Y' : Matrix (Fin D₁) (Fin D₂) ℂ),
      Y * Y' = 1 ∧ Y' * Y = 1 ∧
      ((X : Matrix (Fin D₂) (Fin D₂) ℂ) ∈ Matrix.unitaryGroup (Fin D₂) ℂ → Y' = Yᴴ) ∧
      ∀ i, B i = ζ • (Y * A i * Y') := by
  subst h
  exact ⟨X, (X⁻¹ : GL (Fin D₁) ℂ), X.mul_inv, X.inv_mul,
    fun hu => left_inv_eq_right_inv X.inv_mul (Matrix.mem_unitaryGroup_iff.1 hu), hX⟩

/-- Two tensors related by a pair of mutually inverse rectangular matrices have the same bond
dimension and are related by a similarity across this identification. -/
theorem exists_cast_conj_of_rectangular {n m : ℕ}
    {A : MPTensor α (Fin n)} {B : MPTensor α (Fin m)}
    {Y : Matrix (Fin m) (Fin n) ℂ} {Y' : Matrix (Fin n) (Fin m) ℂ}
    (hYY' : Y * Y' = 1) (hY'Y : Y' * Y = 1) (hY : ∀ i, B i = Y * A i * Y') :
    ∃ (h : n = m) (Z : GL (Fin m) ℂ),
      (Y' = Yᴴ → (Z : Matrix (Fin m) (Fin m) ℂ) ∈ Matrix.unitaryGroup (Fin m) ℂ) ∧
      ∀ i, B i = (Z : Matrix (Fin m) (Fin m) ℂ) *
        cast (by rw [h] : Matrix (Fin n) (Fin n) ℂ = Matrix (Fin m) (Fin m) ℂ) (A i) *
        ((Z⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) := by
  obtain rfl : n = m := by
    simpa using Matrix.square_of_invertible Y' Y hY'Y hYY'
  exact ⟨rfl, ⟨Y, Y', hYY', hY'Y⟩, fun h => Matrix.mem_unitaryGroup_iff.2 (by
    rw [Matrix.star_eq_conjTranspose, ← h]; exact hYY'), hY⟩

/-- **Global similarity from matched sectors and copy weights** (arXiv:1606.00608, Appendix MPV,
lines 1189--1192).

Let the sectors of two sector decompositions be matched by a bijection `β`, equalities of bond
dimensions, phases `ζ_k`, block similarities `X_k` and copy bijections `τ_k`, with
`Q_k^i = ζ_k X_k P_{β k}^i X_k⁻¹` and `ν_{k,q} = ζ_k⁻¹ μ_{β k, τ_k q}`. Then the phases cancel, and
the two assembled tensors have the same bond dimension and are related by one similarity. It is
unitary if every `X_k` is. -/
theorem SectorDecomposition.exists_conj_toTensor_of_matched_weights {P Q : SectorDecomposition α}
    (β : Fin Q.basisCount ≃ Fin P.basisCount)
    (hDim : ∀ k, P.basisDim (β k) = Q.basisDim k)
    (τ : ∀ k, Fin (Q.copies k) ≃ Fin (P.copies (β k)))
    (ζ : Fin Q.basisCount → ℂ) (hζ : ∀ k, ζ k ≠ 0)
    (X : ∀ k, GL (Fin (Q.basisDim k)) ℂ)
    (hConj : ∀ k i, Q.basis k i =
      ζ k • ((X k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
        (cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k))) i *
        (((X k)⁻¹ : GL (Fin (Q.basisDim k)) ℂ) :
          Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)))
    (hWeight : ∀ k q, Q.weight k q = (ζ k)⁻¹ * P.weight (β k) (τ k q)) :
    ∃ (hTotal : P.totalDim = Q.totalDim) (Y : GL (Fin Q.totalDim) ℂ),
      ((∀ k, (X k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) ∈
          Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ) →
        (Y : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) ∈
          Matrix.unitaryGroup (Fin Q.totalDim) ℂ) ∧
      ∀ i, Q.toTensor i =
        (Y : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) *
          cast (by rw [hTotal] :
              Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
              Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)
            (P.toTensor i) *
          ((Y⁻¹ : GL (Fin Q.totalDim) ℂ) : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) := by
  choose V V' hVV' hV'V hVu hV using fun k =>
    exists_rectangular_conj_of_cast (hDim k) (X k) (hConj k)
  obtain ⟨Y, Y', hYY', hY'Y, hYu, hY⟩ :=
    exists_conj_toTensor_of_matched β τ Q.weight V V' hVV' hV'V fun k q i => by
      rw [hV, hWeight, smul_smul, mul_right_comm, inv_mul_cancel₀ (hζ k), one_mul]
  obtain ⟨hTotal, Z, hZu, hZ⟩ := exists_cast_conj_of_rectangular hYY' hY'Y hY
  exact ⟨hTotal, Z, fun hX => hZu (hYu fun k => hVu k (hX k)), hZ⟩

end MPSTensor
