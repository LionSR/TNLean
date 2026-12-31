/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Irreducible.InvariantProjection
public import QICLean.Kraus.Injectivity
public import TNLean.MPS.Tensor
import QICLean.Representation.ZMod2Representation
public import QICLean.Algebra.Combinatorics.ZModTwo

/-!
# `ℤ₂`-graded matrix product states

An even `ℤ₂`-graded matrix product tensor has letters of definite parity,
`𝒫 Aⁱ 𝒫 = (-1)^{|i|} Aⁱ`. This module treats

* the parity matrix, the Koszul sign, and the periodic amplitudes `tr(𝒫 A^w)` and `tr(Y A^w)` of
  even and odd fermion parity, with their translation rules;
* graded irreducibility, and graded injectivity of even and odd type: in the odd case the letters
  span the commutant of an odd matrix `Y` with nonzero scalar square;
* the graded tensor product and the factorization of its periodic amplitudes.

The Kitaev chain in `TNLean.MPS.Examples.KitaevChain` is the standard example of odd type.

## References

* Bultinck, Williamson, Haegeman, Verstraete 2017 (arXiv:1610.07849), Section II (lines 197–397)
  and Appendix A (lines 1111–1155).
* Cirac, Pérez-García, Schuch, Verstraete 2021 (arXiv:2011.12127), Section II.B.4
  (lines 465–482) and Appendix A (lines 2526–2532).
-/

@[expose] public section

open Matrix
open scoped Matrix Kronecker BigOperators

namespace MPSTensor

section GradedAlgebra

variable {α β : Type*} [Fintype β] [DecidableEq β]
variable {pPhys : α → ZMod 2} {pVirt : β → ZMod 2} {A : MPTensor α β} {Y : Matrix β β ℂ}

/-! ### `ℤ₂`-graded parity signs, Koszul signs, and parity operators -/

/-- Source: arXiv:1610.07849, lines 221–228. Parity sign `(-1)^z`. -/
def paritySign (z : ZMod 2) : ℂ := if z = 0 then 1 else -1

/-- Source: arXiv:2011.12127, lines 470–472; arXiv:1610.07849, lines 192, 365.
Koszul exchange sign `(-1)^{|a||b|}`. -/
def koszulSign (a b : ZMod 2) : ℂ := paritySign (a * b)

/-- Total `ℤ₂` parity `∑_k |i_k| mod 2` of a word `w : List α`. -/
def wordParity (p : α → ZMod 2) (w : List α) : ZMod 2 := (w.map p).sum

/-- Source: arXiv:1610.07849, `eq:parity`, lines 222–224. Parity matrix `𝒫 = diag((-1)^{|α|})`. -/
def parityMatrix (p : β → ZMod 2) : Matrix β β ℂ := Matrix.diagonal (fun a => paritySign (p a))

@[simp] lemma paritySign_zero : paritySign 0 = 1 := rfl
@[simp] lemma paritySign_one : paritySign 1 = -1 := by simp [paritySign]

/-- The parity sign is multiplicative. -/
lemma paritySign_add (a b : ZMod 2) :
    paritySign (a + b) = paritySign a * paritySign b := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;> rcases
      ZMod.eq_zero_or_one b with rfl | rfl <;>
    simp [(CharTwo.add_self_eq_zero (1 : ZMod 2))]

private lemma paritySign_mul_self (a : ZMod 2) : paritySign a * paritySign a = 1 := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;> simp

@[simp] lemma wordParity_nil (p : α → ZMod 2) : wordParity p [] = 0 := rfl
@[simp] lemma wordParity_cons (p : α → ZMod 2) (i : α) (w : List α) :
    wordParity p (i :: w) = p i + wordParity p w := by simp [wordParity]

/-- Source: arXiv:1610.07849, line 289 (`𝒫 = 𝒫⁻¹`). Involution property `𝒫² = 1`. -/
@[simp] theorem parityMatrix_mul_self (p : β → ZMod 2) :
    parityMatrix p * parityMatrix p = 1 := by
  ext a b; simp only [parityMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply, paritySign_mul_self]

private lemma parityConj_invol (p : β → ZMod 2) (M : Matrix β β ℂ) :
    parityMatrix p * (parityMatrix p * M * parityMatrix p) * parityMatrix p = M := by
  simp only [Matrix.mul_assoc, parityMatrix_mul_self, Matrix.mul_one]
  rw [← Matrix.mul_assoc, parityMatrix_mul_self, Matrix.one_mul]

private lemma parityConj_mul (p : β → ZMod 2) (M N : Matrix β β ℂ) :
    parityMatrix p * (M * N) * parityMatrix p =
      (parityMatrix p * M * parityMatrix p) * (parityMatrix p * N * parityMatrix p) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (parityMatrix p) (parityMatrix p), parityMatrix_mul_self, Matrix.one_mul]

/-! ### Even graded MPS tensors, odd twists, and periodic contractions -/

/-- Source: arXiv:1610.07849, `eq:parityproperty`, lines 226–228. Even `ℤ₂`-graded MPS tensor:
`𝒫 Aⁱ 𝒫 = (-1)^{|i|} Aⁱ`. -/
def IsGradedMPSTensor (pPhys : α → ZMod 2) (pVirt : β → ZMod 2) (A : MPTensor α β) : Prop :=
  ∀ i : α, parityMatrix pVirt * A i * parityMatrix pVirt = paritySign (pPhys i) • A i

/-- Source: arXiv:1610.07849, Section II.B, lines 236–260. Odd virtual matrix `𝒫 Y 𝒫 = -Y`. -/
def IsOddGradedMatrix (pVirt : β → ZMod 2) (Y : Matrix β β ℂ) : Prop :=
  parityMatrix pVirt * Y * parityMatrix pVirt = -Y

/-- Source: arXiv:1610.07849, `eq:parityproperty`, line 227: `𝒫 Aⁱ = (-1)^{|i|} Aⁱ 𝒫`. -/
theorem IsGradedMPSTensor.parityMatrix_mul (hA : IsGradedMPSTensor pPhys pVirt A) (i : α) :
    parityMatrix pVirt * A i = paritySign (pPhys i) • (A i * parityMatrix pVirt) := by
  rw [← Matrix.mul_one (parityMatrix pVirt * A i), ← parityMatrix_mul_self pVirt,
    ← Matrix.mul_assoc, hA i, Matrix.smul_mul]

private lemma IsOddGradedMatrix.parityMatrix_mul (hY : IsOddGradedMatrix pVirt Y) :
    parityMatrix pVirt * Y = -(Y * parityMatrix pVirt) := by
  rw [← Matrix.mul_one (parityMatrix pVirt * Y), ← parityMatrix_mul_self pVirt,
    ← Matrix.mul_assoc, hY, Matrix.neg_mul]

/-- Source: arXiv:1610.07849, Section II.A, lines 212–228: `𝒫 A^w 𝒫 = (-1)^{|w|} A^w`. -/
theorem IsGradedMPSTensor.evalWord_conj (hA : IsGradedMPSTensor pPhys pVirt A) (w : List α) :
    parityMatrix pVirt * Kraus.evalWord A w * parityMatrix pVirt =
      paritySign (wordParity pPhys w) • Kraus.evalWord A w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [Kraus.evalWord_cons, parityConj_mul, hA i, ih, wordParity_cons, paritySign_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Source: arXiv:1610.07849, line 219. Even-parity graded periodic amplitude `tr(𝒫 A^w)`. -/
def gradedCoeff (pVirt : β → ZMod 2) (A : MPTensor α β) (w : List α) : ℂ :=
  Matrix.trace (parityMatrix pVirt * Kraus.evalWord A w)

/-- Source: arXiv:1610.07849, line 219. Even-parity graded periodic MPV. -/
def gradedMPV (pVirt : β → ZMod 2) (A : MPTensor α β) {N : ℕ} (σ : Fin N → α) : ℂ :=
  gradedCoeff pVirt A (List.ofFn σ)

/-- Source: arXiv:1610.07849, `oddfMPS`, line 239. Twisted periodic amplitude `tr(Y A^w)`. -/
def twistedGradedCoeff (Y : Matrix β β ℂ) (A : MPTensor α β) (w : List α) : ℂ :=
  Matrix.trace (Y * Kraus.evalWord A w)

/-- Source: arXiv:1610.07849, `oddfMPS`, line 239. Twisted periodic MPV. -/
def twistedGradedMPV (Y : Matrix β β ℂ) (A : MPTensor α β) {N : ℕ} (σ : Fin N → α) : ℂ :=
  twistedGradedCoeff Y A (List.ofFn σ)

/-- Physical global `ℤ₂` parity operator `(P_phys ψ)(σ) = (-1)^{|σ|} ψ(σ)`. -/
def physicalParityAction (pPhys : α → ZMod 2) {N : ℕ}
    (ψ : (Fin N → α) → ℂ) : (Fin N → α) → ℂ :=
  fun σ => paritySign (wordParity pPhys (List.ofFn σ)) * ψ σ

private lemma gradedCoeff_parity_eq (hA : IsGradedMPSTensor pPhys pVirt A) (w : List α) :
    paritySign (wordParity pPhys w) * gradedCoeff pVirt A w = gradedCoeff pVirt A w := by
  have h : paritySign (wordParity pPhys w) * gradedCoeff pVirt A w = Matrix.trace
      (parityMatrix pVirt * (parityMatrix pVirt * Kraus.evalWord A w * parityMatrix pVirt)) := by
    rw [hA.evalWord_conj]; simp [gradedCoeff, Matrix.trace_smul]
  rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, parityMatrix_mul_self, Matrix.one_mul,
    Matrix.trace_mul_comm]; rfl

/-- Source: arXiv:1610.07849, line 229. Even-parity contraction vanishes on odd words. -/
theorem IsGradedMPSTensor.gradedCoeff_eq_zero_of_odd (hA : IsGradedMPSTensor pPhys pVirt A)
    {w : List α} (hw : wordParity pPhys w = 1) : gradedCoeff pVirt A w = 0 := by
  have h := gradedCoeff_parity_eq hA w; rw [hw, paritySign_one, neg_one_mul] at h
  linear_combination -h / 2

/-- Source: arXiv:1610.07849, line 229. `gradedMPV` has physical parity eigenvalue `+1`. -/
theorem IsGradedMPSTensor.physicalParityAction_gradedMPV (hA : IsGradedMPSTensor pPhys pVirt A)
    (N : ℕ) :
    physicalParityAction pPhys (gradedMPV pVirt A (N := N)) = gradedMPV pVirt A (N := N) :=
  funext fun σ => gradedCoeff_parity_eq hA (List.ofFn σ)

private lemma twistedGradedCoeff_parity_eq (hA : IsGradedMPSTensor pPhys pVirt A)
    (hY : IsOddGradedMatrix pVirt Y) (w : List α) :
    paritySign (wordParity pPhys w) * twistedGradedCoeff Y A w = -twistedGradedCoeff Y A w := by
  have h : paritySign (wordParity pPhys w) * twistedGradedCoeff Y A w = -Matrix.trace
      ((parityMatrix pVirt * Y * parityMatrix pVirt) *
        (parityMatrix pVirt * Kraus.evalWord A w * parityMatrix pVirt)) := by
    rw [hY, hA.evalWord_conj]; simp [twistedGradedCoeff, Matrix.trace_smul]
  rw [h, ← parityConj_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, parityMatrix_mul_self,
    Matrix.one_mul]; rfl

/-- Source: arXiv:1610.07849, lines 236–240. Odd-twisted contraction vanishes on even words. -/
theorem IsGradedMPSTensor.twistedGradedCoeff_eq_zero_of_even (hA : IsGradedMPSTensor pPhys pVirt A)
    (hY : IsOddGradedMatrix pVirt Y) {w : List α} (hw : wordParity pPhys w = 0) :
    twistedGradedCoeff Y A w = 0 := by
  have h := twistedGradedCoeff_parity_eq hA hY w; rw [hw, paritySign_zero, one_mul] at h
  linear_combination h / 2

/-- Source: arXiv:1610.07849, lines 236–240; arXiv:2011.12127, line 475.
`twistedGradedMPV` has physical parity eigenvalue `-1`. -/
theorem IsGradedMPSTensor.physicalParityAction_twistedGradedMPV
    (hA : IsGradedMPSTensor pPhys pVirt A) (hY : IsOddGradedMatrix pVirt Y) (N : ℕ) :
    physicalParityAction pPhys (twistedGradedMPV Y A (N := N)) =
      -(twistedGradedMPV Y A (N := N)) :=
  funext fun σ => twistedGradedCoeff_parity_eq hA hY (List.ofFn σ)

/-- Source: arXiv:1610.07849, lines 231, 1145. Even-parity translation sign rule:
`tr(𝒫 A^{i₁} A^w) = (-1)^{|i₁|} tr(𝒫 A^w A^{i₁})`. -/
theorem IsGradedMPSTensor.gradedCoeff_cons_eq_append (hA : IsGradedMPSTensor pPhys pVirt A)
    (i : α) (w : List α) :
    gradedCoeff pVirt A (i :: w) = paritySign (pPhys i) * gradedCoeff pVirt A (w ++ [i]) := by
  unfold gradedCoeff
  rw [Kraus.evalWord_cons, Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil,
    Matrix.mul_one, ← Matrix.mul_assoc, hA.parityMatrix_mul i, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, Matrix.mul_assoc, Matrix.trace_mul_comm (A i), ← Matrix.mul_assoc]

/-- Source: arXiv:1610.07849, Appendix A, lines 1137–1145. Koszul-sign periodic translation
invariance for an even-parity graded MPS. -/
theorem IsGradedMPSTensor.gradedCoeff_fermionic_shift (hA : IsGradedMPSTensor pPhys pVirt A)
    (i : α) (w : List α) :
    gradedCoeff pVirt A (i :: w) =
      koszulSign (pPhys i) (wordParity pPhys w) * gradedCoeff pVirt A (w ++ [i]) := by
  rcases ZMod.eq_zero_or_one (wordParity pPhys (i :: w)) with he | ho
  · rw [hA.gradedCoeff_cons_eq_append i w]; congr 1; rw [wordParity_cons] at he
    rcases ZMod.eq_zero_or_one (pPhys i) with h₁ | h₁ <;>
      rcases ZMod.eq_zero_or_one (wordParity pPhys w) with h₂ | h₂ <;> simp
          [koszulSign, h₁, h₂] at he ⊢
  · rw [hA.gradedCoeff_eq_zero_of_odd ho,
      hA.gradedCoeff_eq_zero_of_odd (by simpa [wordParity, add_comm] using ho), mul_zero]

/-- Source: arXiv:1610.07849, lines 241–245, 1153. Odd-parity translation rule when
`Y` commutes with every `Aⁱ`: `tr(Y A^{i₁} A^w) = tr(Y A^w A^{i₁})`. -/
theorem twistedGradedCoeff_cons_eq_append (hComm : ∀ i : α, Y * A i = A i * Y)
    (i : α) (w : List α) :
    twistedGradedCoeff Y A (i :: w) = twistedGradedCoeff Y A (w ++ [i]) := by
  unfold twistedGradedCoeff
  rw [Kraus.evalWord_cons, Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil,
    Matrix.mul_one, ← Matrix.mul_assoc, hComm i, Matrix.mul_assoc, Matrix.trace_mul_comm (A i),
    ← Matrix.mul_assoc]

/-- Source: arXiv:1610.07849, Appendix A, lines 1151–1154. Koszul-sign periodic translation
invariance for an odd-parity graded MPS. -/
theorem IsGradedMPSTensor.twistedGradedCoeff_fermionic_shift (hA : IsGradedMPSTensor pPhys pVirt A)
    (hY : IsOddGradedMatrix pVirt Y) (hComm : ∀ i : α, Y * A i = A i * Y) (i : α) (w : List α) :
    twistedGradedCoeff Y A (i :: w) =
      koszulSign (pPhys i) (wordParity pPhys w) * twistedGradedCoeff Y A (w ++ [i]) := by
  rcases ZMod.eq_zero_or_one (wordParity pPhys (i :: w)) with he | ho
  · rw [hA.twistedGradedCoeff_eq_zero_of_even hY he,
      hA.twistedGradedCoeff_eq_zero_of_even hY (by simpa [wordParity, add_comm] using he), mul_zero]
  · rw [twistedGradedCoeff_cons_eq_append hComm i w, show koszulSign (pPhys i)
      (wordParity pPhys w) = 1 by
      rw [wordParity_cons] at ho; rcases ZMod.eq_zero_or_one (pPhys i) with h₁ | h₁
          <;>
        rcases ZMod.eq_zero_or_one (wordParity pPhys w) with h₂ | h₂ <;>
        simp [koszulSign, h₁, h₂, (CharTwo.add_self_eq_zero (1 : ZMod 2))] at ho ⊢, one_mul]

/-! ### Graded irreducibility and graded injectivity (even and odd types) -/

/-- Source: arXiv:1610.07849, Section II.C, lines 288–305. Nontrivial parity-commuting
invariant orthogonal projection (`P 𝒫 = 𝒫 P`, `Aⁱ P = P Aⁱ P`). -/
def HasGradedInvariantProj (pVirt : β → ZMod 2) (A : MPTensor α β) : Prop :=
  ∃ P : Matrix β β ℂ, IsOrthogonalProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
    P * parityMatrix pVirt = parityMatrix pVirt * P ∧ ∀ i : α, A i * P = P * A i * P

/-- Source: arXiv:1610.07849, Section II.C, lines 288–305. Graded irreducibility. -/
def IsGradedIrreducible (pVirt : β → ZMod 2) (A : MPTensor α β) : Prop :=
  ¬ HasGradedInvariantProj pVirt A

/-- Bosonic irreducibility implies graded irreducibility for every virtual grading. -/
theorem isGradedIrreducible_of_isIrreducibleFamily (pVirt : β → ZMod 2)
    (hIrr : Kraus.IsIrreducibleFamily A) : IsGradedIrreducible pVirt A := by
  rintro ⟨P, hP, h0, h1, -, hI⟩
  exact hIrr ⟨P, hP, h0, h1, fun i => by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, hI i, sub_self]⟩

/-- Even subspace `{M | 𝒫 M 𝒫 = M}` of virtual matrices. -/
def evenMatrixSubspace (pVirt : β → ZMod 2) : Submodule ℂ (Matrix β β ℂ) where
  carrier := {M | parityMatrix pVirt * M * parityMatrix pVirt = M}
  add_mem' {M N} hM hN := show parityMatrix pVirt * (M + N) * parityMatrix pVirt = M + N by
    rw [Matrix.mul_add, Matrix.add_mul, hM, hN]
  zero_mem' := by simp
  smul_mem' c {M} hM := show parityMatrix pVirt * (c • M) * parityMatrix pVirt = c • M by
    rw [Matrix.mul_smul, Matrix.smul_mul, hM]

/-- Commutant `{M | M Y = Y M}` of a virtual matrix `Y`. -/
def matrixCommutant (Y : Matrix β β ℂ) : Submodule ℂ (Matrix β β ℂ) where
  carrier := {M | M * Y = Y * M}
  add_mem' {M N} hM hN := show (M + N) * Y = Y * (M + N) by
    rw [Matrix.add_mul, Matrix.mul_add, hM, hN]
  zero_mem' := by simp
  smul_mem' c {M} hM := show (c • M) * Y = Y * (c • M) by
    rw [Matrix.smul_mul, Matrix.mul_smul, hM]

/-- Even subalgebra `𝒜₀ = {M | 𝒫 M 𝒫 = M ∧ M Y = Y M}` inside `matrixCommutant Y`. -/
def evenCommutantSubspace (pVirt : β → ZMod 2) (Y : Matrix β β ℂ) :
    Submodule ℂ (Matrix β β ℂ) := evenMatrixSubspace pVirt ⊓ matrixCommutant Y

/-- Source: arXiv:1610.07849, Section II.C, lines 344–345. For odd `Y` with `Y² = c·1` (`c ≠ 0`),
its commutant splits as the graded direct sum `𝒜₀ ⊕ Y 𝒜₀`. -/
theorem matrixCommutant_eq_sup_even_odd {c : ℂ} (hY : IsOddGradedMatrix pVirt Y) (hc : c ≠ 0)
    (hYsq : Y * Y = c • 1) :
    matrixCommutant Y =
        evenCommutantSubspace pVirt Y ⊔
          (evenCommutantSubspace pVirt Y).map (LinearMap.mulLeft ℂ Y) ∧
      Disjoint (evenCommutantSubspace pVirt Y)
        ((evenCommutantSubspace pVirt Y).map (LinearMap.mulLeft ℂ Y)) := by
  have hYeq : parityMatrix pVirt * Y * parityMatrix pVirt = -Y := hY
  refine ⟨le_antisymm (fun M hM => ?_) (sup_le inf_le_right ?_), ?_⟩
  · change M * Y = Y * M at hM
    let M' := parityMatrix pVirt * M * parityMatrix pVirt
    let M₀ : Matrix β β ℂ := (1 / 2 : ℂ) • (M + M')
    let M₁ : Matrix β β ℂ := (1 / 2 : ℂ) • (M - M')
    let N₀ : Matrix β β ℂ := c⁻¹ • (Y * M₁)
    have hM'Y : M' * Y = Y * M' := neg_inj.mp <| by
      have h := congrArg (fun X => parityMatrix pVirt * X * parityMatrix pVirt) hM
      rwa [parityConj_mul, parityConj_mul, hYeq, Matrix.mul_neg, Matrix.neg_mul] at h
    have hM0 : M₀ ∈ evenCommutantSubspace pVirt Y := ⟨show _ = M₀ by
      simp only [M₀, M', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        parityConj_invol, add_comm],
      show M₀ * Y = Y * M₀ by
        simp only [M₀, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hM, hM'Y]⟩
    have hM1_odd : parityMatrix pVirt * M₁ * parityMatrix pVirt = -M₁ := by
      ext a b; simp only [M₁, M', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
        Matrix.sub_mul, parityConj_invol, Matrix.neg_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]; ring
    have hN0 : N₀ ∈ evenCommutantSubspace pVirt Y := ⟨show _ = N₀ by
      rw [Matrix.mul_smul, Matrix.smul_mul, parityConj_mul, hYeq, hM1_odd, Matrix.neg_mul,
        Matrix.mul_neg, neg_neg],
      show N₀ * Y = Y * N₀ by
        have hM1Y : M₁ * Y = Y * M₁ := by
          simp only [M₁, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hM, hM'Y]
        simp only [N₀, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hM1Y]⟩
    have hYN : Y * N₀ = M₁ := by
      simp only [N₀, Matrix.mul_smul, ← Matrix.mul_assoc, hYsq, Matrix.smul_mul, Matrix.one_mul,
        smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [show M = M₀ + Y * N₀ by rw [hYN]; ext a b; simp [M₀, M₁]; ring]
    exact Submodule.add_mem_sup hM0 (Submodule.mem_map_of_mem hN0)
  · rintro _ ⟨N, ⟨-, hNcomm⟩, rfl⟩
    change (Y * N) * Y = Y * (Y * N); rw [Matrix.mul_assoc, hNcomm]
  · rw [Submodule.disjoint_def]; rintro _ ⟨hMeven, -⟩ ⟨N, ⟨hNeven, -⟩, rfl⟩
    change parityMatrix pVirt * (Y * N) * parityMatrix pVirt = Y * N at hMeven
    change parityMatrix pVirt * N * parityMatrix pVirt = N at hNeven
    have hneg : Y * N = -(Y * N) :=
      hMeven.symm.trans (by rw [parityConj_mul, hYeq, hNeven, Matrix.neg_mul])
    ext a b; change (Y * N) a b = 0
    have hab := congrFun (congrFun hneg a) b
    simp only [Matrix.neg_apply] at hab; linear_combination hab / 2

/-- Source: arXiv:1610.07849, Section II.C, line 324. Every matrix commuting with odd `Y`
satisfying `Y² = c·1` (`c ≠ 0`) has vanishing graded trace `tr(𝒫 M) = 0`. -/
theorem trace_parityMatrix_mul_eq_zero_of_mem_matrixCommutant {c : ℂ}
    (hY : IsOddGradedMatrix pVirt Y) (hc : c ≠ 0) (hYsq : Y * Y = c • 1)
    {M : Matrix β β ℂ} (hM : M ∈ matrixCommutant Y) :
    Matrix.trace (parityMatrix pVirt * M) = 0 := by
  change M * Y = Y * M at hM
  have hPY : Y * parityMatrix pVirt = -(parityMatrix pVirt * Y) := by
    rw [hY.parityMatrix_mul, neg_neg]
  have h1 : c * Matrix.trace (parityMatrix pVirt * M) =
      Matrix.trace ((parityMatrix pVirt * M * Y) * Y) := by
    simp only [Matrix.mul_assoc, hYsq, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul]
  have h2 : Matrix.trace ((parityMatrix pVirt * M * Y) * Y) =
      -(c * Matrix.trace (parityMatrix pVirt * M)) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPY, Matrix.neg_mul,
      Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc (parityMatrix pVirt), ← hM,
      ← Matrix.mul_assoc (parityMatrix pVirt) M Y, ← h1]
  exact (mul_eq_zero.mp (show (2 * c) * Matrix.trace (parityMatrix pVirt * M) = 0 by
    linear_combination h1 + h2)).resolve_left (mul_ne_zero two_ne_zero hc)

/-- Source: arXiv:1610.07849, Section II.C, lines 339–352. Even-type graded injectivity:
even `ℤ₂`-graded MPS tensor whose matrices span `M_D(ℂ)`. -/
def IsEvenGradedInjective (pPhys : α → ZMod 2) (pVirt : β → ZMod 2) (A : MPTensor α β) : Prop :=
  IsGradedMPSTensor pPhys pVirt A ∧ Kraus.IsInjective A

/-- Source: arXiv:1610.07849, Section II.C, lines 339–352. Odd-type graded injectivity:
even `ℤ₂`-graded MPS tensor whose matrices span `matrixCommutant Y = 𝒜₀ ⊕ Y 𝒜₀` for an
odd matrix `Y` with nonzero scalar square `Y² = c·1`. -/
def IsOddGradedInjective (pPhys : α → ZMod 2) (pVirt : β → ZMod 2) (A : MPTensor α β) : Prop :=
  IsGradedMPSTensor pPhys pVirt A ∧
    ∃ Y : Matrix β β ℂ, IsOddGradedMatrix pVirt Y ∧
      (∃ c : ℂ, c ≠ 0 ∧ Y * Y = c • 1) ∧ Submodule.span ℂ (Set.range A) = matrixCommutant Y

/-- Source: arXiv:1610.07849, lines 348–352; arXiv:2011.12127, lines 475–478. Graded
injectivity: even-type or odd-type graded-injective. -/
def IsGradedInjective (pPhys : α → ZMod 2) (pVirt : β → ZMod 2) (A : MPTensor α β) : Prop :=
  IsEvenGradedInjective pPhys pVirt A ∨ IsOddGradedInjective pPhys pVirt A

/-- A matrix `P` with `(1 - P) M P = 0` for every `M` is `0` or `1`. -/
private lemma eq_zero_or_eq_one_of_forall_mul_mul_eq_zero {P : Matrix β β ℂ}
    (h : ∀ M : Matrix β β ℂ, (1 - P) * M * P = 0) : P = 0 ∨ P = 1 := by
  refine or_iff_not_imp_left.mpr fun hP0 => ?_
  obtain ⟨c, d, hcd⟩ : ∃ c d, P c d ≠ 0 := by
    by_contra h; push Not at h; exact hP0 (Matrix.ext h)
  refine (sub_eq_zero.mp (Matrix.ext fun a b => ?_)).symm
  have h0 := congrFun (congrFun (h (Matrix.single b c 1)) a) d
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single b
    (fun x _ hx => by simp [Matrix.single_mul_apply_of_ne, hx]) (by simp)] at h0
  simpa [hcd] using h0

private lemma lower_zero_of_mem_span {P : Matrix β β ℂ}
    (hInv : ∀ i : α, A i * P = P * A i * P) {M : Matrix β β ℂ}
    (hM : M ∈ Submodule.span ℂ (Set.range A)) : (1 - P) * M * P = 0 := by
  induction hM using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i, rfl⟩ := hx; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, hInv i, sub_self]
  | zero => simp
  | add _ _ _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul, hx, hy, add_zero]
  | smul _ _ _ hx => rw [Matrix.mul_smul, Matrix.smul_mul, hx, smul_zero]

/-- Every even-type graded-injective tensor is graded-irreducible. -/
theorem IsEvenGradedInjective.isGradedIrreducible (hA : IsEvenGradedInjective pPhys pVirt A) :
    IsGradedIrreducible pVirt A := by
  rintro ⟨P, -, hP0, hP1, -, hInv⟩
  exact (eq_zero_or_eq_one_of_forall_mul_mul_eq_zero fun M =>
    lower_zero_of_mem_span hInv (hA.2.span_eq_top ▸ Submodule.mem_top)).elim hP0 hP1

/-- Source: arXiv:1610.07849, Section II.C, lines 339–351. Every odd-type graded-injective
tensor is graded-irreducible. -/
theorem IsOddGradedInjective.isGradedIrreducible (hA : IsOddGradedInjective pPhys pVirt A) :
    IsGradedIrreducible pVirt A := by
  obtain ⟨-, Y, hY, ⟨c, hc, hYsq⟩, hSpan⟩ := hA
  rintro ⟨P, -, hP0, hP1, hPcomm, hInv⟩
  have hPY : Y * parityMatrix pVirt = -(parityMatrix pVirt * Y) := by
    rw [hY.parityMatrix_mul, neg_neg]
  -- `M + c⁻¹ Y M Y` commutes with `Y`.
  have hadd (M : Matrix β β ℂ) : (1 - P) * M * P + c⁻¹ • ((1 - P) * (Y * M * Y) * P) = 0 := by
    have hM : M + c⁻¹ • (Y * M * Y) ∈ matrixCommutant Y := by
      change (M + c⁻¹ • (Y * M * Y)) * Y = Y * (M + c⁻¹ • (Y * M * Y))
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc _ Y Y,
        ← Matrix.mul_assoc Y (Y * M), ← Matrix.mul_assoc Y Y, hYsq]
      simp [smul_smul, inv_mul_cancel₀ hc, add_comm]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
    exact lower_zero_of_mem_span hInv (hSpan ▸ hM)
  -- Replacing `M` by `𝒫 M` changes the sign of the second term.
  have hsub (M : Matrix β β ℂ) : (1 - P) * M * P - c⁻¹ • ((1 - P) * (Y * M * Y) * P) = 0 := by
    have hQ : (1 - P) * parityMatrix pVirt = parityMatrix pVirt * (1 - P) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, hPcomm, Matrix.one_mul, Matrix.mul_one]
    have h : parityMatrix pVirt *
        ((1 - P) * M * P - c⁻¹ • ((1 - P) * (Y * M * Y) * P)) = 0 := by
      rw [← hadd (parityMatrix pVirt * M), ← Matrix.mul_assoc Y, hPY]
      simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, smul_neg,
        ← Matrix.mul_assoc, hQ, ← sub_eq_add_neg]
    simpa [← Matrix.mul_assoc (parityMatrix pVirt) (parityMatrix pVirt)] using
      congrArg (parityMatrix pVirt * ·) h
  refine (eq_zero_or_eq_one_of_forall_mul_mul_eq_zero fun M => ?_).elim hP0 hP1
  have h := congrArg₂ (· + ·) (hadd M) (hsub M)
  simpa [← two_smul ℂ] using h

/-- Source: arXiv:1610.07849, Section II.C, lines 348–352. Every graded-injective tensor
is graded-irreducible. -/
theorem IsGradedInjective.isGradedIrreducible (hA : IsGradedInjective pPhys pVirt A) :
    IsGradedIrreducible pVirt A :=
  hA.elim IsEvenGradedInjective.isGradedIrreducible IsOddGradedInjective.isGradedIrreducible

/-- Source: arXiv:1610.07849, line 324. The even-parity periodic contraction `tr(𝒫 A^w)`
of an odd-type graded-injective tensor vanishes identically for all `w`. -/
theorem IsOddGradedInjective.gradedCoeff_eq_zero (hA : IsOddGradedInjective pPhys pVirt A)
    (w : List α) : gradedCoeff pVirt A w = 0 := by
  obtain ⟨-, Y, hY, ⟨c, hc, hYsq⟩, hSpan⟩ := hA
  exact trace_parityMatrix_mul_eq_zero_of_mem_matrixCommutant hY hc hYsq
    (Kraus.commutes_evalWord_of_commutes_letters Y A
      (fun i => ((hSpan ▸ Submodule.subset_span ⟨i, rfl⟩ : A i ∈ matrixCommutant Y)).symm) w).symm

/-- Source: arXiv:1610.07849, lines 289, 344–352. On a nonempty bond space, an odd-type
graded-injective tensor is never bosonic-normal. -/
theorem IsOddGradedInjective.not_isNormal [Nonempty β] (hA : IsOddGradedInjective pPhys pVirt A) :
    ¬ Kraus.IsNormal A := by
  let φ : Matrix β β ℂ →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap β ℂ ℂ).comp (LinearMap.mulLeft ℂ (parityMatrix pVirt))
  rintro ⟨N, -, hN⟩
  refine Kraus.not_isNBlkInjective_of_linearMap φ
    (fun σ => hA.gradedCoeff_eq_zero (List.ofFn σ)) (parityMatrix pVirt) ?_ hN
  change Matrix.trace (parityMatrix pVirt * parityMatrix pVirt) ≠ 0
  rw [parityMatrix_mul_self, Matrix.trace_one]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- For an odd-type graded-injective tensor with witness `Y`, `wordSpan A N = matrixCommutant Y`
at every positive length `N ≥ 1`. -/
theorem IsOddGradedInjective.wordSpan_eq
    (hSpan : Submodule.span ℂ (Set.range A) = matrixCommutant Y) {N : ℕ} (hN : 0 < N) :
    Kraus.wordSpan A N = matrixCommutant Y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'; clear hN
  induction m with
  | zero => rw [Kraus.wordSpan_one]; exact hSpan
  | succ m ih =>
    rw [Kraus.wordSpan_succ, ih, Kraus.wordSpan_one, hSpan]
    refine le_antisymm (Submodule.mul_le.mpr fun M hM K hK => ?_) fun M hM => ?_
    · change (M * K) * Y = Y * (M * K); change M * Y = Y * M at hM; change K * Y = Y * K at hK
      rw [Matrix.mul_assoc, hK, ← Matrix.mul_assoc, hM, Matrix.mul_assoc]
    · simpa using Submodule.mul_mem_mul hM (show (1 : Matrix β β ℂ) ∈ matrixCommutant Y by
        change (1 : Matrix β β ℂ) * Y = Y * 1; simp)

end GradedAlgebra

/-! ### `ℤ₂`-graded tensor product -/

section GradedTensorProduct

variable {α₁ α₂ β₁ β₂ : Type*} [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]
variable {pPhys₁ : α₁ → ZMod 2} {pPhys₂ : α₂ → ZMod 2}
variable {pVirt₁ : β₁ → ZMod 2} {pVirt₂ : β₂ → ZMod 2}
variable {A : MPTensor α₁ β₁} {B : MPTensor α₂ β₂}

/-- Product grading `|x₁| + |x₂| (mod 2)` on `α₁ × α₂`. -/
def prodParity (p₁ : α₁ → ZMod 2) (p₂ : α₂ → ZMod 2) : α₁ × α₂ → ZMod 2 :=
  fun x => p₁ x.1 + p₂ x.2

/-- Source: arXiv:1610.07849, Section II.D, equation (14), line 365. `ℤ₂`-graded tensor
product `(A ⊗_g B)^{(i, j)}_{(α, γ), (β, δ)} = (-1)^{|γ||i|} Aⁱ_{αβ} Bʲ_{γδ}`. -/
def gradedTensorProd (pPhys₁ : α₁ → ZMod 2) (pVirt₂ : β₂ → ZMod 2)
    (A : MPTensor α₁ β₁) (B : MPTensor α₂ β₂) : MPTensor (α₁ × α₂) (β₁ × β₂) :=
  fun p => Matrix.of fun row col =>
    koszulSign (pVirt₂ row.2) (pPhys₁ p.1) * A p.1 row.1 col.1 * B p.2 row.2 col.2

/-- Koszul interleaving sign `∏_{a < b} (-1)^{|j_a||i_b|}` for reordering two chains. -/
def interleaveKoszulSign (p₁ : α₁ → ZMod 2) (p₂ : α₂ → ZMod 2) : List (α₁ × α₂) → ℂ
  | [] => 1
  | p :: w => koszulSign (p₂ p.2) (wordParity p₁ (w.map Prod.fst)) * interleaveKoszulSign p₁ p₂ w

/-- The power `z` of the fermion parity matrix. -/
def parityPow (p : β₂ → ZMod 2) (z : ZMod 2) : Matrix β₂ β₂ ℂ :=
  if z = 0 then 1 else parityMatrix p

/-- Powers of the parity matrix multiply by adding exponents modulo two. -/
lemma parityPow_add (p : β₂ → ZMod 2) (a b : ZMod 2) :
    parityPow p (a + b) = parityPow p a * parityPow p b := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;> rcases
      ZMod.eq_zero_or_one b with rfl | rfl <;>
    simp [parityPow, (CharTwo.add_self_eq_zero (1 : ZMod 2))]

private lemma parityPow_comm_of_isGraded (hB : IsGradedMPSTensor pPhys₂ pVirt₂ B)
    (j : α₂) (z : ZMod 2) :
    B j * parityPow pVirt₂ z = koszulSign (pPhys₂ j) z • (parityPow pVirt₂ z * B j) := by
  rcases ZMod.eq_zero_or_one z with rfl | rfl
  · simp [parityPow, koszulSign]
  · simp only [parityPow, one_ne_zero, ↓reduceIte, koszulSign, mul_one]
    rw [hB.parityMatrix_mul j, smul_smul, paritySign_mul_self, one_smul]

omit [Fintype β₁] [DecidableEq β₁] in
/-- The letters of the graded tensor product as Kronecker products: the Koszul signs are a power
of the parity matrix of the second factor. -/
lemma gradedTensorProd_eq_kronecker (pPhys₁ : α₁ → ZMod 2) (pVirt₂ : β₂ → ZMod 2)
    (A : MPTensor α₁ β₁) (B : MPTensor α₂ β₂) (p : α₁ × α₂) :
    gradedTensorProd pPhys₁ pVirt₂ A B p = A p.1 ⊗ₖ (parityPow pVirt₂ (pPhys₁ p.1) * B p.2) := by
  ext ⟨a, c⟩ ⟨b, d⟩; simp only [gradedTensorProd, Matrix.of_apply, Matrix.kroneckerMap_apply]
  rcases ZMod.eq_zero_or_one (pPhys₁ p.1) with hp | hp
  · simp [hp, parityPow, koszulSign]
  · simp [hp, parityPow, koszulSign, parityMatrix, Matrix.diagonal_mul]; ring

omit [Fintype β₁] [Fintype β₂] in
private lemma parityMatrix_prodParity (p₁ : β₁ → ZMod 2) (p₂ : β₂ → ZMod 2) :
    parityMatrix (prodParity p₁ p₂) = parityMatrix p₁ ⊗ₖ parityMatrix p₂ := by
  simp only [parityMatrix, Matrix.diagonal_kronecker_diagonal, prodParity, paritySign_add]

/-- Source: arXiv:1610.07849, lines 357–366. The graded tensor product of two even
`ℤ₂`-graded MPS tensors is an even `ℤ₂`-graded MPS tensor. -/
theorem gradedTensorProd_isGradedMPSTensor (hA : IsGradedMPSTensor pPhys₁ pVirt₁ A)
    (hB : IsGradedMPSTensor pPhys₂ pVirt₂ B) :
    IsGradedMPSTensor (prodParity pPhys₁ pPhys₂) (prodParity pVirt₁ pVirt₂)
      (gradedTensorProd pPhys₁ pVirt₂ A B) := fun ⟨i, j⟩ => by
  rw [parityMatrix_prodParity, gradedTensorProd_eq_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, hA i]
  have hr : parityMatrix pVirt₂ * (parityPow pVirt₂ (pPhys₁ i) * B j) * parityMatrix pVirt₂ =
      paritySign (pPhys₂ j) • (parityPow pVirt₂ (pPhys₁ i) * B j) := by
    rcases ZMod.eq_zero_or_one (pPhys₁ i) with hp | hp
    · simp only [hp, parityPow, ↓reduceIte, Matrix.one_mul, hB j]
    · simp only [hp, parityPow, one_ne_zero, ↓reduceIte]
      rw [parityConj_mul, parityMatrix_mul_self, Matrix.one_mul, hB j, Matrix.mul_smul]
  rw [hr, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  simp [prodParity, paritySign_add]

/-- Source: arXiv:1610.07849, lines 357–376. Exact word evaluation of `A ⊗_g B` carrying
`interleaveKoszulSign`. -/
theorem gradedTensorProd_evalWord (hB : IsGradedMPSTensor pPhys₂ pVirt₂ B) (w : List (α₁ × α₂)) :
    Kraus.evalWord (gradedTensorProd pPhys₁ pVirt₂ A B) w =
      interleaveKoszulSign pPhys₁ pPhys₂ w •
        (Kraus.evalWord A (w.map Prod.fst) ⊗ₖ
          (parityPow pVirt₂ (wordParity pPhys₁ (w.map Prod.fst)) *
            Kraus.evalWord B (w.map Prod.snd))) := by
  induction w with
  | nil => simp [interleaveKoszulSign, parityPow]
  | cons p w ih =>
    rcases p with ⟨i, j⟩
    rw [Kraus.evalWord_cons, ih, gradedTensorProd_eq_kronecker, Matrix.mul_smul,
      ← Matrix.mul_kronecker_mul]
    simp only [List.map_cons, Kraus.evalWord_cons, wordParity_cons, interleaveKoszulSign]
    have hmul : (parityPow pVirt₂ (pPhys₁ i) * B j) *
        (parityPow pVirt₂ (wordParity pPhys₁ (w.map Prod.fst)) *
          Kraus.evalWord B (w.map Prod.snd)) =
        koszulSign (pPhys₂ j) (wordParity pPhys₁ (w.map Prod.fst)) •
          (parityPow pVirt₂ (pPhys₁ i + wordParity pPhys₁ (w.map Prod.fst)) *
            (B j * Kraus.evalWord B (w.map Prod.snd))) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B j), parityPow_comm_of_isGraded hB j _,
        Matrix.smul_mul, Matrix.mul_smul, parityPow_add]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.kronecker_smul, smul_smul, mul_comm]

/-- Source: arXiv:1610.07849, Section II.D. Even-times-even factorization of `gradedCoeff`. -/
theorem gradedTensorProd_gradedCoeff (hA : IsGradedMPSTensor pPhys₁ pVirt₁ A)
    (hB : IsGradedMPSTensor pPhys₂ pVirt₂ B) (w : List (α₁ × α₂)) :
    gradedCoeff (prodParity pVirt₁ pVirt₂) (gradedTensorProd pPhys₁ pVirt₂ A B) w =
      interleaveKoszulSign pPhys₁ pPhys₂ w *
        gradedCoeff pVirt₁ A (w.map Prod.fst) * gradedCoeff pVirt₂ B (w.map Prod.snd) := by
  unfold gradedCoeff
  rw [parityMatrix_prodParity, gradedTensorProd_evalWord hB w, Matrix.mul_smul,
    ← Matrix.mul_kronecker_mul, Matrix.trace_smul, Matrix.trace_kronecker, smul_eq_mul, mul_assoc]
  rcases ZMod.eq_zero_or_one (wordParity pPhys₁ (w.map Prod.fst)) with hw | hw
  · simp [hw, parityPow]
  · simp [show Matrix.trace (parityMatrix pVirt₁ * Kraus.evalWord A (w.map Prod.fst)) = 0 from
      hA.gradedCoeff_eq_zero_of_odd hw]

/-- Source: arXiv:1610.07849, lines 372–376. Odd-times-odd factorization with graded
boundary closure `-(Y₁ ⊗_k (𝒫₂ Y₂))`. -/
theorem gradedTensorProd_twistedGradedCoeff {Y₁ : Matrix β₁ β₁ ℂ} {Y₂ : Matrix β₂ β₂ ℂ}
    (hA : IsGradedMPSTensor pPhys₁ pVirt₁ A) (hB : IsGradedMPSTensor pPhys₂ pVirt₂ B)
    (hY₁ : IsOddGradedMatrix pVirt₁ Y₁) (hY₂ : IsOddGradedMatrix pVirt₂ Y₂)
    (w : List (α₁ × α₂)) :
    twistedGradedCoeff (-(Y₁ ⊗ₖ (parityMatrix pVirt₂ * Y₂)))
        (gradedTensorProd pPhys₁ pVirt₂ A B) w =
      interleaveKoszulSign pPhys₁ pPhys₂ w *
        twistedGradedCoeff Y₁ A (w.map Prod.fst) * twistedGradedCoeff Y₂ B (w.map Prod.snd) := by
  unfold twistedGradedCoeff
  rw [gradedTensorProd_evalWord hB w, Matrix.neg_mul, Matrix.mul_smul,
    ← Matrix.mul_kronecker_mul, Matrix.trace_neg, Matrix.trace_smul,
    Matrix.trace_kronecker, smul_eq_mul]
  rcases ZMod.eq_zero_or_one (wordParity pPhys₁ (w.map Prod.fst)) with hw | hw
  · simp [show Matrix.trace (Y₁ * Kraus.evalWord A (w.map Prod.fst)) = 0 from
      hA.twistedGradedCoeff_eq_zero_of_even hY₁ hw]
  · simp only [hw, parityPow, one_ne_zero, ↓reduceIte]
    rw [show (parityMatrix pVirt₂ * Y₂) *
        (parityMatrix pVirt₂ * Kraus.evalWord B (w.map Prod.snd)) =
        -(Y₂ * Kraus.evalWord B (w.map Prod.snd)) by rw [← Matrix.mul_assoc, hY₂, Matrix.neg_mul],
      Matrix.trace_neg, mul_neg, mul_neg, neg_neg, mul_assoc]

end GradedTensorProduct

end MPSTensor
