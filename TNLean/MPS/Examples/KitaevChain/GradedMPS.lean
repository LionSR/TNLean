/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.KitaevChain.Bosonic
import QICLean.Analysis.Real.ComplexSqrt
import QICLean.Representation.ZMod2Representation
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Fermionic `ℤ₂`-graded matrix product states and the Kitaev chain

**Sources.**
* Bultinck, Williamson, Haegeman, Verstraete 2017 (arXiv:1610.07849), Section II (lines 197–397)
  and Appendix A (lines 1111–1155): even `ℤ₂`-graded MPS tensors (`eq:parityproperty`), even- and
  odd-parity periodic contractions with translation sign rules, graded irreducibility and even/odd
  graded injectivity (Section II.C), and stacking two Kitaev chains (Section II.D).
* Cirac, Pérez-García, Schuch, Verstraete 2021 (arXiv:2011.12127), Section II.B.4 (lines 465–482),
  Section III.A.4 (lines 1252–1268), and Appendix A (lines 2526–2532).

Resolves `docs/paper-gaps/rmp_kitaev_chain_bosonic_scope.tex`.
-/

@[expose] public section

open MPTensor Matrix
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

private lemma zmod2_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

@[simp] lemma paritySign_zero : paritySign 0 = 1 := rfl
@[simp] lemma paritySign_one : paritySign 1 = -1 := by simp [paritySign]

private lemma paritySign_add (a b : ZMod 2) :
    paritySign (a + b) = paritySign a * paritySign b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [ZMod.zmod2_one_add_one]

private lemma paritySign_mul_self (a : ZMod 2) : paritySign a * paritySign a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp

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
  rcases zmod2_cases (wordParity pPhys (i :: w)) with he | ho
  · rw [hA.gradedCoeff_cons_eq_append i w]; congr 1; rw [wordParity_cons] at he
    rcases zmod2_cases (pPhys i) with h₁ | h₁ <;>
      rcases zmod2_cases (wordParity pPhys w) with h₂ | h₂ <;> simp [koszulSign, h₁, h₂] at he ⊢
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
  rcases zmod2_cases (wordParity pPhys (i :: w)) with he | ho
  · rw [hA.twistedGradedCoeff_eq_zero_of_even hY he,
      hA.twistedGradedCoeff_eq_zero_of_even hY (by simpa [wordParity, add_comm] using he), mul_zero]
  · rw [twistedGradedCoeff_cons_eq_append hComm i w, show koszulSign (pPhys i)
      (wordParity pPhys w) = 1 by
      rw [wordParity_cons] at ho; rcases zmod2_cases (pPhys i) with h₁ | h₁ <;>
        rcases zmod2_cases (wordParity pPhys w) with h₂ | h₂ <;>
        simp [koszulSign, h₁, h₂, ZMod.zmod2_one_add_one] at ho ⊢, one_mul]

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

private lemma matrix_mul_single_mul_apply (L R : Matrix β β ℂ) (a b c d : β) :
    (L * Matrix.single b c (1 : ℂ) * R) a d = L a b * R c d := by
  simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
  rw [Finset.sum_eq_single c (fun _ _ h => by simp [Ne.symm h])
      (fun h => absurd (Finset.mem_univ c) h),
    Finset.sum_eq_single b (fun _ _ h => by simp [Ne.symm h])
      (fun h => absurd (Finset.mem_univ b) h)]; simp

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
  obtain ⟨a, b, hab⟩ : ∃ a b, (1 - P) a b ≠ 0 := by
    by_contra h; push Not at h; exact sub_ne_zero.mpr hP1.symm (Matrix.ext h)
  obtain ⟨c, d, hcd⟩ : ∃ c d, P c d ≠ 0 := by
    by_contra h; push Not at h; exact hP0 (Matrix.ext h)
  have h0 := congrFun (congrFun (lower_zero_of_mem_span hInv
    (hA.2.span_eq_top ▸ Submodule.mem_top : Matrix.single b c (1 : ℂ) ∈ _)) a) d
  rw [matrix_mul_single_mul_apply] at h0; exact mul_ne_zero hab hcd h0

/-- Source: arXiv:1610.07849, Section II.C, lines 339–351. Every odd-type graded-injective
tensor is graded-irreducible. -/
theorem IsOddGradedInjective.isGradedIrreducible (hA : IsOddGradedInjective pPhys pVirt A) :
    IsGradedIrreducible pVirt A := by
  obtain ⟨-, Y, hY, ⟨c, hc, hYsq⟩, hSpan⟩ := hA
  rintro ⟨P, -, hP0, hP1, hPcomm, hInv⟩
  have hkill : ∀ M ∈ matrixCommutant Y, (1 - P) * M * P = 0 := fun M hM =>
    lower_zero_of_mem_span hInv (hSpan ▸ hM)
  have hYinvL : ∀ X : Matrix β β ℂ, c⁻¹ • (Y * (Y * X)) = X := fun X => by
    rw [← Matrix.mul_assoc, hYsq, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  have hYinvR : ∀ X : Matrix β β ℂ, c⁻¹ • (X * Y * Y) = X := fun X => by
    rw [Matrix.mul_assoc, hYsq, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  let Pp : Matrix β β ℂ := (1 / 2 : ℂ) • (1 + parityMatrix pVirt)
  let Pm : Matrix β β ℂ := (1 / 2 : ℂ) • (1 - parityMatrix pVirt)
  have hPadd : Pp + Pm = 1 := by ext x y; simp [Pp, Pm]; ring
  have hPp2 : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, parityMatrix_mul_self]; ext x y; simp; ring
  have hPmPp : Pm * Pp = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, parityMatrix_mul_self]; ext x y; simp; ring
  have hPPp : P * Pp = Pp * P := by
    simp only [Pp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, hPcomm]
  have hPPm : P * Pm = Pm * P := by
    simp only [Pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, hPcomm]
  have hPpY : Pp * Y = Y * Pm := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hY.parityMatrix_mul]; rw [sub_eq_add_neg]
  have hPmY : Pm * Y = Y * Pp := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hY.parityMatrix_mul, sub_neg_eq_add]
  have hbilin : ∀ x a b y, ((1 - P) * Pp) x a * (Pp * P) b y = 0 := fun x a b y => by
    let E := Matrix.single a b (1 : ℂ); let E₀ := Pp * E * Pp
    have hMmem : E₀ + c⁻¹ • (Y * E₀ * Y) ∈ matrixCommutant Y := by
      change (E₀ + c⁻¹ • (Y * E₀ * Y)) * Y = Y * (E₀ + c⁻¹ • (Y * E₀ * Y))
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hYinvR (Y * E₀), show Y * (Y * E₀ * Y) = Y * (Y * (E₀ * Y)) by simp only [Matrix.mul_assoc],
        hYinvL (E₀ * Y), add_comm]
    have hsec : Pp * (Y * E₀ * Y) * Pp = 0 := by
      rw [show Pp * (Y * E₀ * Y) * Pp = Y * (Pm * Pp) * (E * Pp * Y * Pp) by
        simp only [E₀, Matrix.mul_assoc, ← Matrix.mul_assoc Pp Y, hPpY], hPmPp,
        Matrix.mul_zero, Matrix.zero_mul]
    have h1 : Pp * (E₀ + c⁻¹ • (Y * E₀ * Y)) * Pp = Pp * E * Pp := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul Pp c⁻¹, Matrix.smul_mul c⁻¹, hsec,
        smul_zero, add_zero, show Pp * E₀ * Pp = (Pp * Pp) * E * (Pp * Pp) by
        simp only [E₀, Matrix.mul_assoc], hPp2]
    have hcomm1P : Pp * (1 - P) = (1 - P) * Pp := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hPPp]
    have hprod : ((1 - P) * Pp) * E * (Pp * P) = 0 := by
      calc ((1 - P) * Pp) * E * (Pp * P)
          = (1 - P) * (Pp * E * Pp) * P := by simp only [Matrix.mul_assoc]
        _ = Pp * ((1 - P) * (E₀ + c⁻¹ • (Y * E₀ * Y)) * P) * Pp := by
            rw [← h1]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (1 - P) Pp, ← hcomm1P, Matrix.mul_assoc Pp (1 - P), ← hPPp]
        _ = 0 := by rw [hkill _ hMmem, Matrix.mul_zero, Matrix.zero_mul]
    have hxy := congrFun (congrFun hprod x) y; rwa [matrix_mul_single_mul_apply] at hxy
  have hYkill : (1 - P) * Y * P = 0 := hkill Y rfl
  by_cases hPp0 : Pp * P = 0
  · have hYP : Y * (P * Pm) = 0 := by
      have hYPinv : Y * P = P * Y * P := sub_eq_zero.mp (by simpa [Matrix.sub_mul] using hYkill)
      calc Y * (P * Pm) = (P * Pp) * Y * P := by
            rw [← Matrix.mul_assoc, hYPinv, Matrix.mul_assoc, Matrix.mul_assoc, hPPm,
              ← Matrix.mul_assoc Y Pm, ← hPpY]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPPp, hPp0, Matrix.zero_mul, Matrix.zero_mul]
    have hPm0 : P * Pm = 0 := by rw [← hYinvL (P * Pm), hYP, Matrix.mul_zero, smul_zero]
    exact hP0 (by rw [← Matrix.mul_one P, ← hPadd, Matrix.mul_add, hPPp, hPp0, hPm0, add_zero])
  · obtain ⟨b, y, hby⟩ : ∃ b y, (Pp * P) b y ≠ 0 := by
      by_contra h; push Not at h; exact hPp0 (Matrix.ext h)
    have h1Pp : (1 - P) * Pp = 0 :=
      Matrix.ext fun x a => (mul_eq_zero.mp (hbilin x a b y)).resolve_right hby
    have hPPp_eq : P * Pp = Pp := (sub_eq_zero.mp (by simpa [Matrix.sub_mul] using h1Pp)).symm
    have h1PY : ((1 - P) * Pm) * Y = 0 := by
      rw [Matrix.mul_assoc, hPmY, ← hPPp_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hYkill,
        Matrix.zero_mul]
    have h1Pm : (1 - P) * Pm = 0 := by
      rw [← hYinvR ((1 - P) * Pm), h1PY, Matrix.zero_mul, smul_zero]
    exact hP1 (sub_eq_zero.mp <|
      calc (1 - P : Matrix β β ℂ) = (1 - P) * (Pp + Pm) := by rw [hPadd, Matrix.mul_one]
        _ = 0 := by rw [Matrix.mul_add, h1Pp, h1Pm, add_zero]).symm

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

/-! ### Kitaev chain: odd-type graded injectivity and bosonic parity mixing -/

/-- Source: arXiv:1610.07849, lines 206, 278–281. `ℤ₂` parity `|0| = 0`, `|1| = 1`. -/
def kitaevParity : Fin 2 → ZMod 2 | 0 => 0 | 1 => 1

/-- The Kitaev-chain virtual parity matrix is `𝒫 = diag(1, -1) = σz`. -/
@[simp] theorem parityMatrix_kitaevParity : parityMatrix kitaevParity = pauliZ := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [parityMatrix, kitaevParity, pauliZ]

/-- Source: arXiv:1610.07849, lines 227, 278–281. `kitaevTensor` is an even `ℤ₂`-graded
MPS tensor for `𝒫 = diag(1, -1)`. -/
theorem kitaevTensor_isGradedMPSTensor :
    IsGradedMPSTensor kitaevParity kitaevParity kitaevTensor := fun i => by
  rw [parityMatrix_kitaevParity]; ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [kitaevParity, pauliZ, kitaevTwist, Matrix.mul_apply, Fin.sum_univ_two]

/-- Source: arXiv:1610.07849, lines 255, 280. `kitaevTwist` is odd (`𝒫 Y 𝒫 = -Y`). -/
theorem kitaevTwist_isOddGradedMatrix : IsOddGradedMatrix kitaevParity kitaevTwist := by
  rw [IsOddGradedMatrix, parityMatrix_kitaevParity]; ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliZ, kitaevTwist, Matrix.mul_apply, Fin.sum_univ_two]

/-- Source: arXiv:1610.07849, Section II.C, lines 278–281, 344–351. `{1, Y}` spans the
commutant of `Y` in `M₂(ℂ)` (the Clifford superalgebra `ℂℓ₁`). -/
theorem kitaevTensor_span_eq_matrixCommutant :
    Submodule.span ℂ (Set.range kitaevTensor) = matrixCommutant kitaevTwist := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ =>
      hi ▸ (kitaevTwist_mul_kitaevTensor i).symm) fun M hM => ?_
  change M * kitaevTwist = kitaevTwist * M at hM
  have h00 : M 0 0 = M 1 1 := by
    simpa [kitaevTwist, Matrix.mul_apply] using (congrFun (congrFun hM 1) 0).symm
  have h10 : M 1 0 = -M 0 1 := by
    simpa [kitaevTwist, Matrix.mul_apply] using (congrFun (congrFun hM 0) 0).symm
  rw [show M = M 0 0 • kitaevTensor 0 + M 0 1 • kitaevTensor 1 by
    ext a b; fin_cases a <;> fin_cases b <;> simp [kitaevTwist, h00, h10]]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- Source: arXiv:1610.07849, Section II.C; arXiv:2011.12127, lines 477–478, 1266–1267.
The Kitaev-chain tensor is odd-type graded-injective. -/
theorem kitaevTensor_isOddGradedInjective :
    IsOddGradedInjective kitaevParity kitaevParity kitaevTensor :=
  ⟨kitaevTensor_isGradedMPSTensor, kitaevTwist, kitaevTwist_isOddGradedMatrix,
    ⟨-1, neg_ne_zero.mpr one_ne_zero, by simpa using kitaevTwist_mul_self⟩,
    kitaevTensor_span_eq_matrixCommutant⟩

/-- Source: arXiv:2011.12127, lines 477–478. The Kitaev-chain tensor is graded-injective. -/
theorem kitaevTensor_isGradedInjective :
    IsGradedInjective kitaevParity kitaevParity kitaevTensor :=
  Or.inr kitaevTensor_isOddGradedInjective

/-- Source: arXiv:1610.07849, Section II.C; arXiv:2011.12127, lines 477–478. Unlike its
bosonic reducibility, the Kitaev-chain tensor is graded-irreducible. -/
theorem kitaevTensor_isGradedIrreducible : IsGradedIrreducible kitaevParity kitaevTensor :=
  kitaevTensor_isOddGradedInjective.isGradedIrreducible

/-- Source: arXiv:1610.07849, line 324. The even-parity periodic contraction `tr(𝒫 A^w)`
of the Kitaev chain vanishes identically, leaving only the odd `Y`-twisted state. -/
theorem kitaevTensor_gradedCoeff_eq_zero (w : List (Fin 2)) :
    gradedCoeff kitaevParity kitaevTensor w = 0 :=
  kitaevTensor_isOddGradedInjective.gradedCoeff_eq_zero w

/-- On `N` spinless fermions, `physicalParityAction kitaevParity` acts as `Z^{⊗ N}`. -/
theorem physicalParityAction_kitaevParity_eq_prod_pauliZ {N : ℕ}
    (ψ : (Fin N → Fin 2) → ℂ) (σ : Fin N → Fin 2) :
    physicalParityAction kitaevParity ψ σ = (∏ k : Fin N, pauliZ (σ k) (σ k)) * ψ σ := by
  unfold physicalParityAction; congr 1
  have hprod : ∀ l : List (Fin 2),
      paritySign (wordParity kitaevParity l) = (l.map fun i => pauliZ i i).prod := fun l => by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [wordParity_cons, paritySign_add, ih, List.map_cons, List.prod_cons]
      congr 1; fin_cases i <;> simp [kitaevParity, pauliZ]
  rw [hprod (List.ofFn σ), List.map_ofFn, List.prod_ofFn]; rfl

/-- Source: arXiv:2011.12127, Section III.A.4, lines 1263–1266. For `c ≠ 0` and `N ≥ 1`
(in particular `a_+` and `a_-`), the bosonic sector state is not an eigenstate of `Z^{⊗ N}`. -/
theorem kitaevSectorTensor_not_parity_eigenstate {c : ℂ} (hc : c ≠ 0) {N : ℕ} (hN : 0 < N) :
    ¬ ∃ lam : ℂ,
      physicalParityAction kitaevParity (mpv (kitaevSectorTensor c) (N := N)) =
        lam • mpv (kitaevSectorTensor c) (N := N) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'; rintro ⟨lam, hlam⟩
  have hpar : ∀ k : ℕ, wordParity kitaevParity (List.replicate k (0 : Fin 2)) = 0 := fun k => by
    induction k with | zero => rfl | succ k ih => rw [List.replicate_succ, wordParity_cons, ih]; rfl
  have h0 : List.ofFn (fun _ : Fin (m + 1) => (0 : Fin 2)) = List.replicate (m + 1) 0 :=
    List.ofFn_const (m + 1) 0
  have h1 : List.ofFn (Fin.cons (1 : Fin 2) (fun _ : Fin m => 0)) = 1 :: List.replicate m 0 := by
    rw [List.ofFn_succ]; simp [List.ofFn_const]
  have hev0 := congrFun hlam (fun _ => 0); have hev1 := congrFun hlam (Fin.cons 1 (fun _ => 0))
  have hm0 : mpv (kitaevSectorTensor c) (fun _ : Fin (m + 1) => 0) = 1 := by
    rw [mpv_eq, coeff_eq, kitaevSectorTensor_evalWord, h0]; simp [List.count_replicate]
  have hm1 : mpv (kitaevSectorTensor c) (Fin.cons 1 (fun _ : Fin m => 0)) = c := by
    rw [mpv_eq, coeff_eq, kitaevSectorTensor_evalWord, h1]; simp [List.count_replicate]
  simp only [physicalParityAction, Pi.smul_apply, smul_eq_mul, h0, hpar, paritySign_zero,
    hm0, mul_one] at hev0
  simp only [physicalParityAction, Pi.smul_apply, smul_eq_mul, h1, wordParity_cons, hpar,
    add_zero, show kitaevParity 1 = 1 from rfl, paritySign_one, neg_one_mul, hm1] at hev1
  rw [← hev0, one_mul] at hev1
  exact hc ((mul_eq_zero.mp (show (2 : ℂ) * c = 0 by linear_combination -hev1)).resolve_left
    two_ne_zero)

/-! ### `ℤ₂`-graded tensor product and stacking of two Kitaev chains -/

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

private lemma parityPow_add (p : β₂ → ZMod 2) (a b : ZMod 2) :
    parityPow p (a + b) = parityPow p a * parityPow p b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [parityPow, ZMod.zmod2_one_add_one]

private lemma parityPow_comm_of_isGraded (hB : IsGradedMPSTensor pPhys₂ pVirt₂ B)
    (j : α₂) (z : ZMod 2) :
    B j * parityPow pVirt₂ z = koszulSign (pPhys₂ j) z • (parityPow pVirt₂ z * B j) := by
  rcases zmod2_cases z with rfl | rfl
  · simp [parityPow, koszulSign]
  · simp only [parityPow, one_ne_zero, ↓reduceIte, koszulSign, mul_one]
    rw [hB.parityMatrix_mul j, smul_smul, paritySign_mul_self, one_smul]

omit [Fintype β₁] [DecidableEq β₁] in
private lemma gradedTensorProd_eq_kronecker (pPhys₁ : α₁ → ZMod 2) (pVirt₂ : β₂ → ZMod 2)
    (A : MPTensor α₁ β₁) (B : MPTensor α₂ β₂) (p : α₁ × α₂) :
    gradedTensorProd pPhys₁ pVirt₂ A B p = A p.1 ⊗ₖ (parityPow pVirt₂ (pPhys₁ p.1) * B p.2) := by
  ext ⟨a, c⟩ ⟨b, d⟩; simp only [gradedTensorProd, Matrix.of_apply, Matrix.kroneckerMap_apply]
  rcases zmod2_cases (pPhys₁ p.1) with hp | hp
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
    rcases zmod2_cases (pPhys₁ i) with hp | hp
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
  rcases zmod2_cases (wordParity pPhys₁ (w.map Prod.fst)) with hw | hw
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
  rcases zmod2_cases (wordParity pPhys₁ (w.map Prod.fst)) with hw | hw
  · simp [show Matrix.trace (Y₁ * Kraus.evalWord A (w.map Prod.fst)) = 0 from
      hA.twistedGradedCoeff_eq_zero_of_even hY₁ hw]
  · simp only [hw, parityPow, one_ne_zero, ↓reduceIte]
    rw [show (parityMatrix pVirt₂ * Y₂) *
        (parityMatrix pVirt₂ * Kraus.evalWord B (w.map Prod.snd)) =
        -(Y₂ * Kraus.evalWord B (w.map Prod.snd)) by rw [← Matrix.mul_assoc, hY₂, Matrix.neg_mul],
      Matrix.trace_neg, mul_neg, mul_neg, neg_neg, mul_assoc]

end GradedTensorProduct

/-- Source: arXiv:1610.07849, lines 393–396. Reduced bond-dimension-two even-type graded
MPS tensor of two stacked Kitaev chains: `{1, -iσz, -iσx, Y}`. -/
def kitaevDoubleReducedTensor : MPTensor (Fin 2 × Fin 2) (Fin 2)
  | (0, 0) => 1 | (1, 1) => (-Complex.I) • pauliZ
  | (0, 1) => (-Complex.I) • pauliX | (1, 0) => kitaevTwist

/-- Source: arXiv:1610.07849, lines 393–397. The reduced two-Kitaev tensor
`{1, -iσz, -iσx, Y}` is an even-type graded-injective fermionic MPS tensor. -/
theorem kitaevDoubleReducedTensor_isEvenGradedInjective :
    IsEvenGradedInjective (prodParity kitaevParity kitaevParity) kitaevParity
      kitaevDoubleReducedTensor := by
  refine ⟨fun ⟨i, j⟩ => ?_, ?_⟩
  · rw [parityMatrix_kitaevParity]
    fin_cases i <;> fin_cases j <;>
      simp [kitaevDoubleReducedTensor, prodParity, kitaevParity, pauliZ, pauliX_literal,
        kitaevTwist, Matrix.one_fin_two, ZMod.zmod2_one_add_one]
  · rw [Kraus.IsInjective, eq_top_iff]; intro M _
    have hI := Complex.I_mul_I
    rw [show M = ((M 0 0 + M 1 1) / 2) • kitaevDoubleReducedTensor (0, 0) +
        (Complex.I * (M 0 0 - M 1 1) / 2) • kitaevDoubleReducedTensor (1, 1) +
        (Complex.I * (M 0 1 + M 1 0) / 2) • kitaevDoubleReducedTensor (0, 1) +
        ((M 0 1 - M 1 0) / 2) • kitaevDoubleReducedTensor (1, 0) by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [kitaevDoubleReducedTensor, pauliZ, pauliX_literal, kitaevTwist]
      · linear_combination (M 0 0 - M 1 1) / 2 * hI
      · linear_combination (M 0 1 + M 1 0) / 2 * hI
      · linear_combination (M 0 1 + M 1 0) / 2 * hI
      · linear_combination -(M 0 0 - M 1 1) / 2 * hI]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0, 0), rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, 1), rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0, 1), rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, 0), rfl⟩))

/-- The permutation `(a, b) ↦ (a + b, a)` of two bits. -/
def kitaevDoublePerm : Equiv.Perm (Fin 2 × Fin 2) where
  toFun p := (p.1 + p.2, p.1); invFun p := (p.2, p.1 + p.2)
  left_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> rfl
  right_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> rfl

/-- The unitary matrix that diagonalizes the virtual parity of the Kitaev chain. -/
noncomputable def kitaevDiagUnitary : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 1; -Complex.I, Complex.I]

/-- Source: arXiv:1610.07849, lines 377–391. Parity-preserving unitary `W = P_CNOT (U₂ ⊗ 1)`
block-diagonalizing `kitaevTensor ⊗_g kitaevTensor` into `σz^{p.2} ⊗ R^p`. -/
noncomputable def kitaevDoubleGauge : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of (fun r c => if r = kitaevDoublePerm c then (1 : ℂ) else 0) *
    (kitaevDiagUnitary ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))

private lemma kitaevDiagUnitary_props :
    kitaevDiagUnitaryᴴ * kitaevDiagUnitary = 1 ∧
    kitaevDiagUnitaryᴴ * kitaevTwist * kitaevDiagUnitary = (-Complex.I) • pauliZ := by
  have hinv : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * 2 = 1 := by
    rw [Complex.ofReal_sqrt_inv_mul_self 2 (by norm_num)]; norm_num
  have hH : kitaevDiagUnitaryᴴ = (Real.sqrt 2 : ℂ)⁻¹ • !![1, Complex.I; 1, -Complex.I] := by
    rw [Matrix.eta_fin_two kitaevDiagUnitaryᴴ]; simp [kitaevDiagUnitary, Complex.conj_ofReal]
  rw [hH, kitaevDiagUnitary]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  constructor
  · rw [show !![1, Complex.I; 1, -Complex.I] * !![1, 1; -Complex.I, Complex.I] = (2 : ℂ) • 1 by
      simp [Matrix.one_fin_two, one_add_one_eq_two], smul_smul, hinv, one_smul]
  · rw [show !![1, Complex.I; 1, -Complex.I] * kitaevTwist * !![1, 1; -Complex.I, Complex.I] =
      (2 : ℂ) • ((-Complex.I) • pauliZ) by simp [kitaevTwist, pauliZ, two_mul],
      smul_smul, hinv, one_smul]

private lemma kitaevDoubleGauge_conj_submatrix (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    kitaevDoubleGaugeᴴ * M * kitaevDoubleGauge =
      (kitaevDiagUnitaryᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        M.submatrix kitaevDoublePerm kitaevDoublePerm *
        (kitaevDiagUnitary ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun r c => if r = kitaevDoublePerm c then 1 else 0
  have hPconj : Pᴴ * M * P = M.submatrix kitaevDoublePerm kitaevDoublePerm := by
    rw [Matrix.mul_assoc]; ext r c
    have hcol : ∀ x, (M * P) x c = M x (kitaevDoublePerm c) := fun x => by
      simp [P, Matrix.mul_apply]
    simp [P, Matrix.mul_apply, Matrix.conjTranspose_apply, hcol]
  change (P * (kitaevDiagUnitary ⊗ₖ 1))ᴴ * M * (P * (kitaevDiagUnitary ⊗ₖ 1)) = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← hPconj]; simp only [Matrix.mul_assoc]

/-- The matrices `1`, `σx`, `Y`, `σz` over the integers, indexed by two bits. -/
private def kitaevBlockInt : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℤ
  | 0, 0 => 1 | 0, 1 => !![0, 1; 1, 0] | 1, 0 => !![0, 1; -1, 0] | 1, 1 => !![1, 0; 0, -1]

private lemma kitaevBlockInt_map (i j : Fin 2) :
    (kitaevBlockInt i j).map (Int.cast : ℤ → ℂ) =
      if i = 0 then (if j = 0 then 1 else pauliX) else (if j = 0 then kitaevTwist else pauliZ) := by
  rw [Matrix.eta_fin_two (Matrix.map _ _)]
  fin_cases i <;> fin_cases j <;>
    simp [kitaevBlockInt, kitaevTwist, pauliZ, pauliX_literal, Matrix.one_fin_two]

private lemma kitaevTensor_eq_map (i : Fin 2) :
    kitaevTensor i = (kitaevBlockInt i 0).map (Int.cast : ℤ → ℂ) := by
  rw [kitaevBlockInt_map]
  fin_cases i <;> simp [kitaevTwist, kitaevTensor, Matrix.one_fin_two]

private lemma gradedTensorProd_submatrix_kitaevDoublePerm (p : Fin 2 × Fin 2) :
    (gradedTensorProd kitaevParity kitaevParity kitaevTensor kitaevTensor p).submatrix
        kitaevDoublePerm kitaevDoublePerm =
      (kitaevBlockInt p.2 0).map (Int.cast : ℤ → ℂ) ⊗ₖ
        (kitaevBlockInt p.1 p.2).map (Int.cast : ℤ → ℂ) := by
  have h : ∀ i j u v u' v' : Fin 2, (if kitaevParity u * kitaevParity i = 0 then 1 else -1) *
      kitaevBlockInt i 0 (u + v) (u' + v') * kitaevBlockInt j 0 u u' =
        kitaevBlockInt j 0 u u' * kitaevBlockInt i j v v' := by decide +kernel
  ext ⟨u, v⟩ ⟨u', v'⟩
  simp only [gradedTensorProd, Matrix.submatrix_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    koszulSign, paritySign, kitaevTensor_eq_map, Matrix.map_apply]
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (h p.1 p.2 u v u' v')

/-- Source: arXiv:1610.07849, Section II.D, lines 377–396. `kitaevDoubleGauge` is unitary,
preserves virtual parity (`Wᴴ 𝒫_prod W = 1 ⊗ σz`), sends `-(Y ⊗_k (σz Y))` to `σz ⊗ (i σz)`,
and block-diagonalizes `kitaevTensor ⊗_g kitaevTensor` into `σz^{p.2} ⊗ R^p`. -/
theorem kitaevDouble_gauge_blockDiagonal :
    kitaevDoubleGaugeᴴ * kitaevDoubleGauge = 1 ∧
    kitaevDoubleGaugeᴴ * parityMatrix (prodParity kitaevParity kitaevParity) *
        kitaevDoubleGauge = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ ∧
    kitaevDoubleGaugeᴴ * (-(kitaevTwist ⊗ₖ (pauliZ * kitaevTwist))) *
        kitaevDoubleGauge = pauliZ ⊗ₖ (Complex.I • pauliZ) ∧
    ∀ p : Fin 2 × Fin 2,
      kitaevDoubleGaugeᴴ *
          gradedTensorProd kitaevParity kitaevParity kitaevTensor kitaevTensor p *
          kitaevDoubleGauge =
        (if p.2 = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else pauliZ) ⊗ₖ
          kitaevDoubleReducedTensor p := by
  have hkron : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      (kitaevDiagUnitaryᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (A ⊗ₖ B) *
        (kitaevDiagUnitary ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        (kitaevDiagUnitaryᴴ * A * kitaevDiagUnitary) ⊗ₖ B := fun A B => by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := kitaevDoubleGauge_conj_submatrix 1; rw [Matrix.mul_one] at h1
    rw [h1, show (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).submatrix
        kitaevDoublePerm kitaevDoublePerm = 1 by ext r c; simp [Matrix.one_apply],
      Matrix.mul_one, ← Matrix.mul_kronecker_mul, kitaevDiagUnitary_props.1,
      Matrix.mul_one, Matrix.one_kronecker_one]
  · have h : ∀ x, prodParity kitaevParity kitaevParity (kitaevDoublePerm x) =
        kitaevParity x.2 := by decide
    rw [kitaevDoubleGauge_conj_submatrix, show (parityMatrix (prodParity kitaevParity
        kitaevParity)).submatrix kitaevDoublePerm kitaevDoublePerm = 1 ⊗ₖ pauliZ by
      rw [← parityMatrix_kitaevParity, parityMatrix, parityMatrix,
        Matrix.submatrix_diagonal_equiv, ← Matrix.diagonal_one,
        Matrix.diagonal_kronecker_diagonal]
      simp only [Function.comp_def, h, one_mul],
      hkron, Matrix.mul_one, kitaevDiagUnitary_props.1]
  · have h := gradedTensorProd_submatrix_kitaevDoublePerm (1, 1)
    simp only [gradedTensorProd_eq_kronecker, kitaevBlockInt_map, parityPow, kitaevTensor_one,
      parityMatrix_kitaevParity, show kitaevParity 1 = 1 from rfl, one_ne_zero, ↓reduceIte] at h
    rw [Matrix.mul_neg, Matrix.neg_mul, kitaevDoubleGauge_conj_submatrix, h, hkron,
      kitaevDiagUnitary_props.2, Matrix.smul_kronecker, Matrix.kronecker_smul, neg_smul, neg_neg]
  · rintro ⟨i, j⟩
    rw [kitaevDoubleGauge_conj_submatrix, gradedTensorProd_submatrix_kitaevDoublePerm, hkron,
      kitaevBlockInt_map, kitaevBlockInt_map]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero,
        kitaevDoubleReducedTensor, Matrix.mul_one, kitaevDiagUnitary_props.1,
        kitaevDiagUnitary_props.2, Matrix.smul_kronecker, Matrix.kronecker_smul]

private lemma evalWord_kitaevDouble_diag (w : List (Fin 2 × Fin 2)) :
    Kraus.evalWord (fun p : Fin 2 × Fin 2 =>
        (if p.2 = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else pauliZ) ⊗ₖ
          kitaevDoubleReducedTensor p) w =
      parityPow kitaevParity (wordParity kitaevParity (w.map Prod.snd)) ⊗ₖ
        Kraus.evalWord kitaevDoubleReducedTensor w := by
  induction w with
  | nil => simp [parityPow]
  | cons p w ih =>
    rw [Kraus.evalWord_cons, Kraus.evalWord_cons, ih, ← Matrix.mul_kronecker_mul,
      List.map_cons, wordParity_cons, parityPow_add]
    congr 1; rcases p with ⟨i, j⟩; fin_cases j <;> simp [kitaevParity, parityPow]

private lemma kitaevTwist_mul_evalWord_doubleReduced (w : List (Fin 2 × Fin 2)) :
    kitaevTwist * Kraus.evalWord kitaevDoubleReducedTensor w =
      paritySign (wordParity kitaevParity (w.map Prod.snd)) •
        (Kraus.evalWord kitaevDoubleReducedTensor w * kitaevTwist) := by
  have hstep : ∀ p : Fin 2 × Fin 2, kitaevTwist * kitaevDoubleReducedTensor p =
      paritySign (kitaevParity p.2) • (kitaevDoubleReducedTensor p * kitaevTwist) := by
    rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
      simp [kitaevDoubleReducedTensor, kitaevParity, kitaevTwist, pauliZ, pauliX_literal]
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [Kraus.evalWord_cons, ← Matrix.mul_assoc, hstep p, Matrix.smul_mul, Matrix.mul_assoc, ih,
      Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, List.map_cons, wordParity_cons,
      paritySign_add]

/-- Source: arXiv:1610.07849, Section II.D, lines 357–397. Stacking two odd-type Kitaev
chains via `⊗_g` yields, up to `2i`, the even-parity periodic contraction of the even-type
graded-injective tensor `kitaevDoubleReducedTensor = {1, -iσz, -iσx, Y}`. -/
theorem kitaevDouble_twistedCoeff_eq_reduced_gradedCoeff (w : List (Fin 2 × Fin 2)) :
    interleaveKoszulSign kitaevParity kitaevParity w *
        kitaevTwistedCoeff (w.map Prod.fst) * kitaevTwistedCoeff (w.map Prod.snd) =
      (2 * Complex.I) * gradedCoeff kitaevParity kitaevDoubleReducedTensor w := by
  obtain ⟨hU, -, hClose, hBlocks⟩ := kitaevDouble_gauge_blockDiagonal
  have hUr : kitaevDoubleGauge * kitaevDoubleGaugeᴴ = 1 := mul_eq_one_comm.mp hU
  have hfac := gradedTensorProd_twistedGradedCoeff
    kitaevTensor_isGradedMPSTensor kitaevTensor_isGradedMPSTensor
    kitaevTwist_isOddGradedMatrix kitaevTwist_isOddGradedMatrix w
  rw [parityMatrix_kitaevParity] at hfac
  have hInt : ∀ p, gradedTensorProd kitaevParity kitaevParity kitaevTensor kitaevTensor p *
      kitaevDoubleGauge = kitaevDoubleGauge *
        ((if p.2 = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else pauliZ) ⊗ₖ
          kitaevDoubleReducedTensor p) := fun p => by
    rw [← hBlocks p, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUr, Matrix.one_mul]
  have heval : kitaevDoubleGaugeᴴ * Kraus.evalWord
      (gradedTensorProd kitaevParity kitaevParity kitaevTensor kitaevTensor) w *
      kitaevDoubleGauge =
      parityPow kitaevParity (wordParity kitaevParity (w.map Prod.snd)) ⊗ₖ
        Kraus.evalWord kitaevDoubleReducedTensor w := by
    rw [Matrix.mul_assoc, Kraus.evalWord_intertwine _ _ _ hInt w, ← Matrix.mul_assoc, hU,
      Matrix.one_mul, evalWord_kitaevDouble_diag]
  have htr : ∀ X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, Matrix.trace (X * Y) =
      Matrix.trace ((kitaevDoubleGaugeᴴ * X * kitaevDoubleGauge) *
        (kitaevDoubleGaugeᴴ * Y * kitaevDoubleGauge)) := fun X Y => by
    calc Matrix.trace (X * Y) = Matrix.trace ((X * (kitaevDoubleGauge * kitaevDoubleGaugeᴴ) * Y *
          kitaevDoubleGauge) * kitaevDoubleGaugeᴴ) := by
          simp only [Matrix.mul_assoc, hUr, Matrix.mul_one]
      _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  change interleaveKoszulSign kitaevParity kitaevParity w *
      twistedGradedCoeff kitaevTwist kitaevTensor (w.map Prod.fst) *
      twistedGradedCoeff kitaevTwist kitaevTensor (w.map Prod.snd) = _
  rw [← hfac]; unfold twistedGradedCoeff gradedCoeff
  rw [parityMatrix_kitaevParity, htr, hClose, heval, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rcases zmod2_cases (wordParity kitaevParity (w.map Prod.snd)) with hw | hw
  · have hcomm : Kraus.evalWord kitaevDoubleReducedTensor w ∈ matrixCommutant kitaevTwist := by
      have h := kitaevTwist_mul_evalWord_doubleReduced w
      rw [hw, paritySign_zero, one_smul] at h; exact h.symm
    have hZ0 := trace_parityMatrix_mul_eq_zero_of_mem_matrixCommutant
      kitaevTwist_isOddGradedMatrix (neg_ne_zero.mpr one_ne_zero)
      (by simpa using kitaevTwist_mul_self) hcomm
    rw [parityMatrix_kitaevParity] at hZ0
    rw [hw, parityPow]; simp only [↓reduceIte, Matrix.mul_one, hZ0, mul_zero]
  · simp [hw, parityPow, pauliZ_sq]; ring

end MPSTensor
