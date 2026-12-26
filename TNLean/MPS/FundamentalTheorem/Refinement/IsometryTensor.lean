/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.Defs
public import TNLean.MPS.Transfer.Irreducible.Periodic
import QICLean.Algebra.Word.OrderedProduct
import TNLean.MPS.Tensor.Words.CyclicTrace
import TNLean.MPS.Tensor.Physical.PhysicalIndexMixing

/-!
# Theorem 4.1, forward direction

This module constructs the tensor \(C\) from the refinement isometry
\(W\) in arXiv:1708.00029, lines 735--743. The corrected forward
implication is proved in `Theorem41ForwardBlockForm`.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

/-! ## Theorem 4.1 — forward direction (`p`-refinability ⇒ `p`-divisibility) -/

section Theorem41Forward

variable {α : Type*} [Fintype α] {D : ℕ}

/-- Evaluation of the tensor \(C\) defined from \(W\) on a blocked word is a \(W\)-weighted sum
of evaluations of the original tensor.

If `C τ = ∑_σ W(τ, σ) • B σ` is the isometric mixing of an MPS tensor
`B : MPTensor α (Fin D)` by `W : Matrix ι α ℂ`, then for every `N` and
every `τ : Fin N → ι`,
`Kraus.evalWord C (List.ofFn τ) = ∑_σ (∏_k W (τ k) (σ k)) • Kraus.evalWord B (List.ofFn σ)`.

This is the coefficient-expansion identity used in both directions of Theorem 4.1:
in the forward direction it rewrites a refinement witness as `SameMPV` for the
tensor \(C\), and in the reverse direction it expands the blocked witness
produced by Wolf Theorem 2.1(4). -/
theorem evalWord_sum_smul_ofFn
    {ι : Type*} [Finite ι] (B : MPTensor α (Fin D)) (W : Matrix ι α ℂ) :
    ∀ (N : ℕ) (τ : Fin N → ι),
      Kraus.evalWord (fun τ' : ι => ∑ σ' : α, W τ' σ' • B σ') (List.ofFn τ) =
        ∑ σ : Fin N → α,
          (∏ k : Fin N, W (τ k) (σ k)) • Kraus.evalWord B (List.ofFn σ) := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  intro N τ
  rw [evalWord_ofFn_eq_prod, List.prod_ofFn_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [List.prod_ofFn_smul, evalWord_ofFn_eq_prod]

private theorem mpv_sum_smul_ofFn
    {ι : Type*} [Finite ι] (B : MPTensor α (Fin D)) (W : Matrix ι α ℂ)
    (N : ℕ) (τ : Fin N → ι) :
    mpv (fun τ' : ι => ∑ σ' : α, W τ' σ' • B σ') τ =
      ∑ σ : Fin N → α,
        (∏ k : Fin N, W (τ k) (σ k)) * coeff B (List.ofFn σ) := by
  have : Fintype ι := Fintype.ofFinite ι
  simp [mpv_eq, coeff_eq, evalWord_sum_smul_ofFn, Matrix.trace_sum, Matrix.trace_smul]

/-- Physical-index mixing by a fixed matrix preserves `SameMPV`. -/
theorem sameMPV_sum_smul_ofFn
    {ι : Type*} [Finite ι] {D₁ D₂ : ℕ} (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (W : Matrix ι α ℂ)
    (hAB : SameMPV A B) :
    SameMPV
      (fun τ : ι => ∑ σ : α, W τ σ • A σ)
      (fun τ : ι => ∑ σ : α, W τ σ • B σ) := by
  intro N τ
  rw [mpv_sum_smul_ofFn, mpv_sum_smul_ofFn]
  exact Finset.sum_congr rfl fun σ _ => congrArg _ (hAB N σ)

/-- A physical-index isometry preserves periodicity and its period. -/
theorem isPeriodic_kraus_isometry [DecidableEq α]
    {ι : Type*} [Fintype ι] {p : ℕ} (B : MPTensor α (Fin D))
    (W : Matrix ι α ℂ) (hW : Wᴴ * W = 1)
    (hB : IsPeriodic p B) :
    IsPeriodic p (fun τ : ι => ∑ σ : α, W τ σ • B σ) := by
  let C : MPTensor ι (Fin D) := fun τ => ∑ σ : α, W τ σ • B σ
  have hEq : Kraus.mapLM C = Kraus.mapLM B := by
    simpa [C] using transferMap_kraus_isometry B W hW
  have hIrrMapB : IsIrreducibleMap (Kraus.mapLM B) :=
    Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B hB.irreducible
  have hIrrMapC : IsIrreducibleMap (Kraus.mapLM C) := by
    simpa [hEq] using hIrrMapB
  refine ⟨Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM C hIrrMapC,
    isLeftCanonical_kraus_isometry B W hW hB.leftCanonical,
    hB.period_pos, ?_⟩
  simpa [C, hEq] using hB.peripheral_eq

/-- Physical mixing commutes with a weighted direct sum, letter by letter.
Source: arXiv:1708.00029, Section 4.2, lines 834--845. -/
theorem toTensorFromBlocks_sum_smul {α β : Type*} [Fintype α] {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (B : (k : Fin r) → MPTensor α (Fin (dim k)))
    (W : Matrix β α ℂ) (τ : β) :
    ∑ σ, W τ σ • toTensorFromBlocks μ B σ =
      toTensorFromBlocks μ (fun k τ ↦ ∑ σ, W τ σ • B k σ) τ := by
  classical
  ext x y
  simp only [toTensorFromBlocks, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
  split_ifs with h
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ smul_comm _ _ _
  · simp

/-- A physical-index isometry preserves irreducible form II. -/
noncomputable def isIrreducibleForm_kraus_isometry [DecidableEq α]
    {ι : Type*} [Fintype ι] (B : MPTensor α (Fin D))
    (W : Matrix ι α ℂ) (hW : Wᴴ * W = 1)
    (hB : IsIrreducibleForm B) :
    IsIrreducibleForm (fun τ : ι => ∑ σ : α, W τ σ • B σ) where
  r := hB.r
  dim := hB.dim
  blocks k τ := ∑ σ : α, W τ σ • hB.blocks k σ
  μ := hB.μ
  period := hB.period
  periodic k := isPeriodic_kraus_isometry (B := hB.blocks k) W hW (hB.periodic k)
  weight_pos := hB.weight_pos
  sameMPV N τ :=
    (sameMPV_sum_smul_ofFn B (toTensorFromBlocks (μ := hB.μ) hB.blocks) W hB.sameMPV N τ).trans
      (by rw [funext (toTensorFromBlocks_sum_smul hB.μ hB.blocks W)])

section Refinable

variable {d : ℕ}

/-- **The tensor \(C\) in the forward proof of Theorem 4.1.**

From a `p`-refinement witness `(A, W)` for `B`, the tensor
`C τ := ∑_σ W(τ, σ) • B σ` has the same transfer map as `B` and the same MPV
family as `Kraus.block A p`.

This is the tensor \(C\) of arXiv:1708.00029, lines 735--743:
\[
  C^{i_1,\ldots,i_p}=\sum_i W^{(i_1,\ldots,i_p),i}B^i .
\]
The theorem records the formal consequences of this definition before the
paper applies the equal-case periodic Fundamental Theorem. -/
theorem pRefinementCanonicalization_pullback
    (B : MPSTensor d D) (p : ℕ)
    (hRefine : IsPRefinable B p) :
    ∃ (D' : ℕ) (A : MPSTensor d D')
      (W : Matrix (Fin p → Fin d) (Fin d) ℂ),
      Wᴴ * W = 1 ∧
      Kraus.mapLM (fun τ : Fin p → Fin d => ∑ σ : Fin d, W τ σ • B σ) =
        Kraus.mapLM B ∧
      SameMPV₂Pos (fun τ : Fin p → Fin d => ∑ σ : Fin d, W τ σ • B σ)
        (Kraus.block A p) := by
  rcases hRefine with ⟨D', A, W, hW, hCoeff⟩
  refine ⟨D', A, W, hW, transferMap_kraus_isometry B W hW, ?_⟩
  intro N hN τ
  rw [mpv_sum_smul_ofFn]
  simpa [mpv_eq] using (hCoeff N hN τ).symm

/-- **The tensor \(C\) is still in irreducible form II.**

If the refined tensor `B` is already in irreducible form II, then the tensor
`C τ := ∑_σ W(τ, σ) • B σ` coming from a `p`-refinement witness is again in
irreducible form II, has the same transfer map as `B`, and has the same MPV
family as `Kraus.block A p`. This formalizes the sentence in arXiv:1708.00029,
lines 744--745, that \(C\), viewed with \((i_1,\ldots,i_p)\) as one physical
index, is again in irreducible form II. -/
theorem pRefinementCanonicalization_pullback_of_irreducibleForm
    (B : MPSTensor d D) (hB : IsIrreducibleForm B) (p : ℕ)
    (hRefine : IsPRefinable B p) :
    ∃ (D' : ℕ) (A : MPSTensor d D')
      (W : Matrix (Fin p → Fin d) (Fin d) ℂ)
      (_ : IsIrreducibleForm
        (fun τ : Fin p → Fin d => ∑ σ : Fin d, W τ σ • B σ)),
      Wᴴ * W = 1 ∧
      Kraus.mapLM (fun τ : Fin p → Fin d => ∑ σ : Fin d, W τ σ • B σ) =
        Kraus.mapLM B ∧
      SameMPV₂Pos (fun τ : Fin p → Fin d => ∑ σ : Fin d, W τ σ • B σ)
        (Kraus.block A p) := by
  obtain ⟨D', A, W, hW, hTransfer, hSame⟩ :=
    pRefinementCanonicalization_pullback B p hRefine
  exact ⟨D', A, W, isIrreducibleForm_kraus_isometry B W hW hB, hW, hTransfer, hSame⟩

end Refinable

end Theorem41Forward

end MPSTensor
